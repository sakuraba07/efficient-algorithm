//! Output-sensitive sparse multiplication.
//!
//! Exponent vectors are mapped to `Z/N` by a random additive hash, so the product becomes a cyclic
//! convolution of length `N` (a power of two close to the number of output terms). A second
//! convolution with exponent-weighted inputs gives, in every bucket, the sum of `c * e` next to
//! the sum of `c`; in a bucket holding a single output term their quotient is the (packed)
//! exponent `e` (the "derivative trick" of Huang, ISSAC 2019). Recovered terms are subtracted from
//! every table built so far, which may isolate further terms (peeling, as in invertible Bloom
//! lookup tables); what is left is resolved with fresh, smaller tables. The result is finally
//! checked by evaluating both sides at a random point.
use crate::field::{MONT_R, Q, add, batch_inv, batch_inv_mont, mont, mul, sub, to_mont};
use crate::ntt::{Tables, reduce_2q};
use crate::poly::{SparsePoly, SplitMix};
use std::time::Instant;

#[derive(Clone, Debug)]
pub struct Options {
    /// Worker threads (1 = sequential).
    pub threads: usize,
    /// Each table has at least `alpha` times the estimated number of unresolved terms.
    pub alpha: f64,
    /// Seed for the hash functions and the verification point.
    pub seed: u64,
    /// Check the product at a random point.
    pub verify: bool,
    /// Number of tables kept for peeling.
    pub max_tables: usize,
    /// Assumed upper bound on the average number of terms in an unresolved bucket.
    pub multiplicity_cap: f64,
    /// A table is kept for peeling only if at least this fraction of its buckets was empty.
    pub keep_empty_fraction: f64,
}

impl Default for Options {
    fn default() -> Self {
        Options {
            threads: 1,
            alpha: 1.0,
            seed: 0x5EED,
            verify: true,
            max_tables: 6,
            keep_empty_fraction: 0.05,
            multiplicity_cap: 2.4,
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct Round {
    pub log_n: u32,
    /// Terms read off the fresh table directly.
    pub direct: usize,
    /// Further terms found by peeling across tables.
    pub peeled: usize,
    /// Nonzero buckets left in the fresh table afterwards.
    pub unresolved_buckets: usize,
    pub empty_buckets: usize,
}

#[derive(Clone, Debug, Default)]
pub struct Stats {
    pub rounds: Vec<Round>,
    pub t_scale: f64,
    pub t_tables: f64,
    pub t_fill: f64,
    pub t_forward: f64,
    pub t_pointwise: f64,
    pub t_inverse: f64,
    pub t_subtract: f64,
    pub t_scan: f64,
    pub t_peel: f64,
    pub t_sort: f64,
    pub t_verify: f64,
}

#[derive(Debug)]
pub enum Error {
    /// The exponent vectors of the product cannot be packed into one field element (the product
    /// of the per-variable ranges exceeds the modulus).
    ExponentsTooWide { bits: u32 },
    /// No progress after many rounds (should not happen for non-adversarial inputs).
    TooManyRounds,
    /// The final random evaluation check failed.
    VerificationFailed,
}

/// Packing of the exponent vectors of the product into one integer below `Q`. Variable 0 is the
/// most significant, so the integer order of packed exponents is the lexicographic order, and
/// packing is additive (no carries between variables, because every field has room for the
/// largest exponent of the product).
///
/// Bit fields are used when they fit (decoding is shifts and masks); otherwise a mixed radix
/// representation with radix `bound + 1` per variable, which is as tight as possible.
struct Layout {
    bounds: Vec<u64>,
    bitfield: bool,
    shifts: Vec<u32>,
    masks: Vec<u64>,
    /// Place values of the mixed radix representation.
    mults: Vec<u64>,
    /// Packed exponents are below this value.
    limit: u64,
}

impl Layout {
    fn new(f: &SparsePoly, g: &SparsePoly) -> Result<Self, Error> {
        let bounds: Vec<u64> = f
            .max_degrees()
            .iter()
            .zip(g.max_degrees())
            .map(|(a, b)| *a as u64 + b as u64)
            .collect();
        let nvars = bounds.len();
        let widths: Vec<u32> = bounds.iter().map(|b| 64 - b.leading_zeros()).collect();
        let bits: u32 = widths.iter().sum();
        let mut shifts = vec![0u32; nvars];
        let mut masks = vec![0u64; nvars];
        let mut mults = vec![1u64; nvars];
        let mut limit = 1u128;
        let bitfield = bits <= 61;
        let mut acc = 0u32;
        for j in (0..nvars).rev() {
            if bitfield {
                shifts[j] = acc;
                masks[j] = if widths[j] == 0 {
                    0
                } else {
                    (1u64 << widths[j]) - 1
                };
                acc += widths[j];
            } else {
                if limit >= Q as u128 {
                    return Err(Error::ExponentsTooWide { bits });
                }
                mults[j] = limit as u64;
                limit *= bounds[j] as u128 + 1;
            }
        }
        if bitfield {
            limit = 1u128 << bits;
        } else if limit >= Q as u128 {
            return Err(Error::ExponentsTooWide { bits });
        }
        Ok(Layout {
            bounds,
            bitfield,
            shifts,
            masks,
            mults,
            limit: limit as u64,
        })
    }

    #[inline(always)]
    fn pack(&self, e: &[u32]) -> u64 {
        let mut p = 0u64;
        if self.bitfield {
            for (ej, s) in e.iter().zip(&self.shifts) {
                p |= (*ej as u64) << s;
            }
        } else {
            for (ej, m) in e.iter().zip(&self.mults) {
                p += *ej as u64 * m;
            }
        }
        p
    }

    /// Calls `visit(j, e_j)` for every variable.
    #[inline(always)]
    fn for_each_field(&self, p: u64, mut visit: impl FnMut(usize, u64)) {
        if self.bitfield {
            for j in 0..self.bounds.len() {
                visit(j, (p >> self.shifts[j]) & self.masks[j]);
            }
        } else {
            let mut rem = p;
            for (j, m) in self.mults.iter().enumerate() {
                let ej = rem / m;
                rem -= ej * m;
                visit(j, ej);
            }
        }
    }

    /// Hash of a packed exponent, or `None` if it is not a possible exponent of the product.
    #[inline(always)]
    fn hash_checked(&self, p: u64, r: &[u64], mask: u64) -> Option<u64> {
        if p >= self.limit {
            return None;
        }
        let mut h = 0u64;
        let mut ok = true;
        self.for_each_field(p, |j, ej| {
            ok &= ej <= self.bounds[j];
            h = h.wrapping_add(ej.wrapping_mul(r[j]));
        });
        if ok { Some(h & mask) } else { None }
    }

    #[inline(always)]
    fn hash(&self, p: u64, r: &[u64], mask: u64) -> u64 {
        let mut h = 0u64;
        self.for_each_field(p, |j, ej| h = h.wrapping_add(ej.wrapping_mul(r[j])));
        h & mask
    }
}

/// Runs `jobs` on up to `threads` threads.
fn run_parallel<'a>(threads: usize, jobs: Vec<Box<dyn FnOnce() + Send + 'a>>) {
    if threads <= 1 || jobs.len() <= 1 {
        for job in jobs {
            job();
        }
        return;
    }
    let mut queues: Vec<Vec<Box<dyn FnOnce() + Send + 'a>>> =
        (0..threads.min(jobs.len())).map(|_| Vec::new()).collect();
    let nq = queues.len();
    for (i, job) in jobs.into_iter().enumerate() {
        queues[i % nq].push(job);
    }
    std::thread::scope(|scope| {
        for queue in queues {
            scope.spawn(move || {
                for job in queue {
                    job();
                }
            });
        }
    });
}

/// Hashed images of a polynomial: `(bucket, c)` and `(bucket, c * e)` for every term `c x^e`.
type Hashed = (Vec<(u32, u64)>, Vec<(u32, u64)>);

fn hashed_terms(poly: &SparsePoly, coeffs: &[u64], packed: &[u64], r: &[u64], mask: u64) -> Hashed {
    let mut plain = Vec::with_capacity(poly.len());
    let mut weighted = Vec::with_capacity(poly.len());
    for (i, e) in poly.exps.chunks_exact(poly.nvars).enumerate() {
        let mut h = 0u64;
        for (ej, rj) in e.iter().zip(r) {
            h = h.wrapping_add((*ej as u64).wrapping_mul(*rj));
        }
        let idx = (h & mask) as u32;
        plain.push((idx, coeffs[i]));
        weighted.push((idx, mul(coeffs[i], packed[i])));
    }
    (plain, weighted)
}

/// One hashed image of the residual product: bucket `i` holds the sum of `c` (in `plain`) and of
/// `c * e` (in `weighted`) over the not yet recovered terms `c x^e` whose hash is `i`.
struct Table {
    plain: Vec<u64>,
    weighted: Vec<u64>,
    r: Vec<u64>,
    mask: u64,
}

/// Pointwise products in the transform domain: `a <- a * b` and, if given, `a1 <- a1 * b + a * b1`
/// (results carry a Montgomery factor).
fn pointwise(a: &mut [u64], a1: Option<&mut [u64]>, b: &[u64], b1: &[u64], threads: usize) {
    let chunk = a.len().div_ceil(threads.max(1)).max(1);
    match a1 {
        None => std::thread::scope(|scope| {
            for (a, b) in a.chunks_mut(chunk).zip(b.chunks(chunk)) {
                scope.spawn(move || {
                    for (x, y) in a.iter_mut().zip(b) {
                        *x = mont(reduce_2q(*x), reduce_2q(*y));
                    }
                });
            }
        }),
        Some(a1) => std::thread::scope(|scope| {
            for ((a, a1), (b, b1)) in a
                .chunks_mut(chunk)
                .zip(a1.chunks_mut(chunk))
                .zip(b.chunks(chunk).zip(b1.chunks(chunk)))
            {
                scope.spawn(move || {
                    for i in 0..a.len() {
                        let (x, x1) = (reduce_2q(a[i]), reduce_2q(a1[i]));
                        let (y, y1) = (reduce_2q(b[i]), reduce_2q(b1[i]));
                        a[i] = mont(x, y);
                        a1[i] = add(mont(x1, y), mont(x, y1));
                    }
                });
            }
        }),
    }
}

/// Builds the table of the full product `f * g` for the hash `r` (length `2^log_n`).
///
/// With `probe`, the plain product is computed first and the function returns `Err(empty)` if
/// fewer than 16 buckets are empty (the table is too small to be useful), before spending the
/// other half of the work.
#[allow(clippy::too_many_arguments)]
fn product_table(
    f: &SparsePoly,
    g: &SparsePoly,
    cf: &[u64],
    cg: &[u64],
    pf: &[u64],
    pg: &[u64],
    r: Vec<u64>,
    log_n: u32,
    tb: &Tables,
    threads: usize,
    probe: bool,
    stats: &mut Stats,
) -> Result<Table, usize> {
    let n = 1usize << log_n;
    let mask = (n - 1) as u64;
    let t0 = Instant::now();
    let ((hf, hf1), (hg, hg1)) = (
        hashed_terms(f, cf, pf, &r, mask),
        hashed_terms(g, cg, pg, &r, mask),
    );
    let (mut a, mut b) = (vec![0u64; n], vec![0u64; n]);
    stats.t_fill += t0.elapsed().as_secs_f64();

    if probe {
        let t0 = Instant::now();
        let per = threads.div_ceil(2).max(1);
        {
            let (a, b, hf, hg) = (&mut a, &mut b, &hf, &hg);
            run_parallel(
                threads,
                vec![
                    Box::new(move || tb.forward_sparse(a, hf, per)),
                    Box::new(move || tb.forward_sparse(b, hg, per)),
                ],
            );
        }
        stats.t_forward += t0.elapsed().as_secs_f64();
        let t0 = Instant::now();
        let mut c = a.clone();
        pointwise(&mut c, None, &b, &[], threads);
        tb.inverse_par(&mut c, MONT_R, threads);
        stats.t_inverse += t0.elapsed().as_secs_f64();
        let empty = c.iter().filter(|x| **x == 0).count();
        if empty < 16 {
            return Err(empty);
        }
        let t0 = Instant::now();
        let (mut a1, mut b1) = (vec![0u64; n], vec![0u64; n]);
        {
            let (a1, b1, hf1, hg1) = (&mut a1, &mut b1, &hf1, &hg1);
            run_parallel(
                threads,
                vec![
                    Box::new(move || tb.forward_sparse(a1, hf1, per)),
                    Box::new(move || tb.forward_sparse(b1, hg1, per)),
                ],
            );
        }
        stats.t_forward += t0.elapsed().as_secs_f64();
        let t0 = Instant::now();
        pointwise(&mut a, Some(&mut a1), &b, &b1, threads);
        drop(a);
        drop(b);
        drop(b1);
        tb.inverse_par(&mut a1, MONT_R, threads);
        stats.t_inverse += t0.elapsed().as_secs_f64();
        return Ok(Table {
            plain: c,
            weighted: a1,
            r,
            mask,
        });
    }

    let t0 = Instant::now();
    let (mut a1, mut b1) = (vec![0u64; n], vec![0u64; n]);
    {
        // Four transforms: spread the threads over them.
        let per = threads.div_ceil(4).max(1);
        let (a, a1, b, b1) = (&mut a, &mut a1, &mut b, &mut b1);
        let (hf, hf1, hg, hg1) = (&hf, &hf1, &hg, &hg1);
        run_parallel(
            threads,
            vec![
                Box::new(move || tb.forward_sparse(a, hf, per)),
                Box::new(move || tb.forward_sparse(a1, hf1, per)),
                Box::new(move || tb.forward_sparse(b, hg, per)),
                Box::new(move || tb.forward_sparse(b1, hg1, per)),
            ],
        );
    }
    stats.t_forward += t0.elapsed().as_secs_f64();

    let t0 = Instant::now();
    pointwise(&mut a, Some(&mut a1), &b, &b1, threads);
    drop(b);
    drop(b1);
    stats.t_pointwise += t0.elapsed().as_secs_f64();

    let t0 = Instant::now();
    {
        let per = threads.div_ceil(2).max(1);
        let (a, a1) = (&mut a, &mut a1);
        run_parallel(
            threads,
            vec![
                Box::new(move || tb.inverse_par(a, MONT_R, per)),
                Box::new(move || tb.inverse_par(a1, MONT_R, per)),
            ],
        );
    }
    stats.t_inverse += t0.elapsed().as_secs_f64();
    Ok(Table {
        plain: a,
        weighted: a1,
        r,
        mask,
    })
}

/// Removes `terms` from a table. With `collect`, returns the buckets it touched that are still
/// nonzero (without duplicates, as long as `terms` fits in one batch; otherwise a bucket can
/// appear once per batch, which is harmless).
///
/// Large batches are first partitioned by bucket range, so that the updates of one partition stay
/// in cache; each thread then owns a contiguous range of partitions.
fn remove_terms(
    table: &mut Table,
    terms: &[(u64, u64)],
    layout: &Layout,
    threads: usize,
    collect: bool,
) -> Vec<u32> {
    let n = table.plain.len();
    let log_n = n.trailing_zeros();
    let (r, mask) = (&table.r, table.mask);
    let mut touched = Vec::new();
    if terms.len() < 1 << 14 || log_n <= 16 {
        for &(p, c) in terms {
            let i = layout.hash(p, r, mask) as usize;
            table.plain[i] = sub(table.plain[i], c);
            table.weighted[i] = sub(table.weighted[i], mul(c, p));
            if collect && table.plain[i] != 0 {
                touched.push(i as u32);
            }
        }
        touched.sort_unstable();
        touched.dedup();
        return touched;
    }
    let threads = threads.max(1);
    let part_bits = (log_n - 15).min(10);
    let parts = 1usize << part_bits;
    let shift = log_n - part_bits;
    let parts_per_thread = parts.div_ceil(threads);
    for batch in terms.chunks(1 << 22) {
        let chunk = batch.len().div_ceil(threads);
        let buffers: Vec<Vec<Vec<(u32, u64, u64)>>> = std::thread::scope(|scope| {
            let handles: Vec<_> = batch
                .chunks(chunk)
                .map(|part| {
                    scope.spawn(move || {
                        let mut local: Vec<Vec<(u32, u64, u64)>> = (0..parts)
                            .map(|_| Vec::with_capacity(part.len() / parts * 5 / 4 + 16))
                            .collect();
                        for &(p, c) in part {
                            let i = layout.hash(p, r, mask);
                            local[(i >> shift) as usize].push((i as u32, c, mul(c, p)));
                        }
                        local
                    })
                })
                .collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let buffers = &buffers;
        let span = parts_per_thread << shift;
        let found: Vec<Vec<u32>> = std::thread::scope(|scope| {
            let handles: Vec<_> = table
                .plain
                .chunks_mut(span)
                .zip(table.weighted.chunks_mut(span))
                .enumerate()
                .map(|(t, (plain, weighted))| {
                    scope.spawn(move || {
                        let lo = t * span;
                        let mut touched = Vec::new();
                        let first = t * parts_per_thread;
                        for k in first..(first + parts_per_thread).min(parts) {
                            for local in buffers {
                                for &(i, c, cp) in &local[k] {
                                    let j = i as usize - lo;
                                    plain[j] = sub(plain[j], c);
                                    weighted[j] = sub(weighted[j], cp);
                                    if collect && plain[j] != 0 {
                                        touched.push(i);
                                    }
                                }
                            }
                        }
                        // Threads own disjoint bucket ranges, so this removes all duplicates.
                        touched.sort_unstable();
                        touched.dedup();
                        touched
                    })
                })
                .collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        for part in found {
            touched.extend(part);
        }
    }
    touched
}

/// A term found alone in a bucket: `(packed exponent, coefficient, bucket)`.
type Found = (u64, u64, u32);

/// Scans a table: removes the terms sitting alone in a bucket from it and returns them, plus the
/// number of buckets that were empty.
fn scan_table(table: &mut Table, layout: &Layout, threads: usize) -> (Vec<Found>, usize) {
    let n = table.plain.len();
    let chunk = n.div_ceil(threads.max(1));
    let (r, mask) = (&table.r, table.mask);
    let parts: Vec<(Vec<Found>, usize)> = std::thread::scope(|scope| {
        let handles: Vec<_> = table
            .plain
            .chunks_mut(chunk)
            .zip(table.weighted.chunks_mut(chunk))
            .enumerate()
            .map(|(k, (plain, weighted))| {
                scope.spawn(move || {
                    let lo = k * chunk;
                    let mut found = Vec::new();
                    let mut empty = 0usize;
                    let mut idxs: Vec<u32> = Vec::with_capacity(4096);
                    let mut invs: Vec<u64> = Vec::with_capacity(4096);
                    let mut scratch: Vec<u64> = Vec::with_capacity(4096);
                    // Batches small enough to stay in cache.
                    for start in (0..plain.len()).step_by(4096) {
                        idxs.clear();
                        invs.clear();
                        let end = (start + 4096).min(plain.len());
                        for (off, &c) in plain[start..end].iter().enumerate() {
                            let i = start + off;
                            if c != 0 {
                                idxs.push(i as u32);
                                invs.push(c);
                            } else if weighted[i] == 0 {
                                empty += 1;
                            }
                        }
                        batch_inv_mont(&mut invs, &mut scratch);
                        for (&i, &ci) in idxs.iter().zip(&invs) {
                            let i = i as usize;
                            let p = mont(weighted[i], ci);
                            let bucket = (lo + i) as u64;
                            if layout.hash_checked(p, r, mask) == Some(bucket) {
                                found.push((p, plain[i], bucket as u32));
                                plain[i] = 0;
                                weighted[i] = 0;
                            }
                        }
                    }
                    (found, empty)
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let empty = parts.iter().map(|p| p.1).sum();
    let mut found = Vec::with_capacity(parts.iter().map(|p| p.0.len()).sum());
    for (part, _) in parts {
        found.extend(part);
    }
    (found, empty)
}

/// Looks at the given buckets of a table and returns the terms sitting alone in one of them.
///
/// A term that also sits alone in a bucket of one of the `earlier` tables is skipped: it was
/// already reported when that table was inspected in the same wave (a bucket can only come to
/// hold a single term through a removal, and every bucket touched by a removal is inspected).
fn inspect_buckets(
    table: &Table,
    earlier: &[Table],
    buckets: &[u32],
    layout: &Layout,
    threads: usize,
) -> Vec<(u64, u64)> {
    let threads = if buckets.len() < 4096 {
        1
    } else {
        threads.max(1)
    };
    let chunk = buckets.len().div_ceil(threads).max(1);
    let parts: Vec<Vec<(u64, u64)>> = std::thread::scope(|scope| {
        let handles: Vec<_> = buckets
            .chunks(chunk)
            .map(|part| {
                scope.spawn(move || {
                    let mut found = Vec::new();
                    let mut invs: Vec<u64> = Vec::with_capacity(4096);
                    let mut scratch: Vec<u64> = Vec::with_capacity(4096);
                    for block in part.chunks(4096) {
                        invs.clear();
                        invs.extend(block.iter().map(|&i| table.plain[i as usize].max(1)));
                        batch_inv_mont(&mut invs, &mut scratch);
                        for (&i, &ci) in block.iter().zip(&invs) {
                            let c = table.plain[i as usize];
                            if c == 0 {
                                continue;
                            }
                            let p = mont(table.weighted[i as usize], ci);
                            if layout.hash_checked(p, &table.r, table.mask) != Some(i as u64) {
                                continue;
                            }
                            let cp = table.weighted[i as usize];
                            let duplicate = earlier.iter().any(|t| {
                                let k = layout.hash(p, &t.r, t.mask) as usize;
                                t.plain[k] == c && t.weighted[k] == cp
                            });
                            if !duplicate {
                                found.push((p, c));
                            }
                        }
                    }
                    found
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    parts.concat()
}

/// Splits `known` into `parts` ranges of packed exponents and sorts each (largest first), so that
/// the concatenation is sorted.
fn parallel_sort(known: Vec<(u64, u64)>, parts: usize) -> Vec<Vec<(u64, u64)>> {
    if parts <= 1 || known.len() < 1 << 16 {
        let mut k = known;
        k.sort_unstable_by_key(|x| std::cmp::Reverse(x.0));
        return vec![k];
    }
    let mut sample: Vec<u64> = known
        .iter()
        .step_by(known.len() / 4096)
        .map(|t| t.0)
        .collect();
    sample.sort_unstable_by(|x, y| y.cmp(x));
    // Splitter j is the smallest key of part j (parts are in decreasing key order).
    let splitters: Vec<u64> = (1..parts)
        .map(|j| sample[j * sample.len() / parts])
        .collect();
    let splitters = &splitters;
    let chunk = known.len().div_ceil(parts);
    let local: Vec<Vec<Vec<(u64, u64)>>> = std::thread::scope(|scope| {
        let handles: Vec<_> = known
            .chunks(chunk)
            .map(|part| {
                scope.spawn(move || {
                    let mut buckets: Vec<Vec<(u64, u64)>> = (0..parts)
                        .map(|_| Vec::with_capacity(part.len() / parts * 5 / 4 + 16))
                        .collect();
                    for &t in part {
                        buckets[splitters.partition_point(|&s| s > t.0)].push(t);
                    }
                    buckets
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    drop(known);
    let local = &local;
    std::thread::scope(|scope| {
        let handles: Vec<_> = (0..parts)
            .map(|j| {
                scope.spawn(move || {
                    let mut all: Vec<(u64, u64)> =
                        Vec::with_capacity(local.iter().map(|l| l[j].len()).sum());
                    for l in local {
                        all.extend_from_slice(&l[j]);
                    }
                    all.sort_unstable_by_key(|x| std::cmp::Reverse(x.0));
                    all
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    })
}

/// Product of two sparse polynomials (terms sorted lexicographically, largest first).
pub fn mul_sparse(
    f: &SparsePoly,
    g: &SparsePoly,
    opts: &Options,
) -> Result<(SparsePoly, Stats), Error> {
    assert_eq!(f.nvars, g.nvars);
    let nvars = f.nvars;
    let mut stats = Stats::default();
    if f.is_empty() || g.is_empty() {
        return Ok((
            SparsePoly {
                nvars,
                exps: vec![],
                coeffs: vec![],
            },
            stats,
        ));
    }
    let layout = Layout::new(f, g)?;
    let layout = &layout;
    let pf: Vec<u64> = f.exps.chunks_exact(nvars).map(|e| layout.pack(e)).collect();
    let pg: Vec<u64> = g.exps.chunks_exact(nvars).map(|e| layout.pack(e)).collect();
    let threads = opts.threads.max(1);
    let mut rng = SplitMix(opts.seed);

    // Substitute x_j -> rho_j x_j with random rho_j. Coefficients of distinct terms then look
    // independent, so a bucket holding several terms does not pass for a single term (with
    // structured coefficients, e.g. two equal ones, the quotient would be the average exponent).
    let t0 = Instant::now();
    let rhos: Vec<u64> = (0..nvars).map(|_| 1 + rng.next() % (Q - 1)).collect();
    // Powers in Montgomery form: one Montgomery product per use.
    let power_tables = |xs: &[u64]| -> Vec<Vec<u64>> {
        xs.iter()
            .zip(&layout.bounds)
            .map(|(&x, &bound)| {
                let mut t = Vec::with_capacity(bound as usize + 1);
                let mut acc = to_mont(1);
                for _ in 0..=bound {
                    t.push(acc);
                    acc = mul(acc, x);
                }
                t
            })
            .collect()
    };
    let scale = power_tables(&rhos);
    let scaled = |poly: &SparsePoly| -> Vec<u64> {
        poly.exps
            .chunks_exact(nvars)
            .zip(&poly.coeffs)
            .map(|(e, &c)| {
                let mut c = c;
                for (j, &ej) in e.iter().enumerate() {
                    if ej != 0 {
                        c = mont(c, scale[j][ej as usize]);
                    }
                }
                c
            })
            .collect()
    };
    let (cf, cg) = (scaled(f), scaled(g));
    stats.t_scale += t0.elapsed().as_secs_f64();

    let mut ntt: Tables = Tables::new(1, 1);
    let mut tables: Vec<Table> = Vec::new();
    let mut known: Vec<(u64, u64)> = Vec::new();
    let max_len = f.len().max(g.len());
    let mut log_n = (usize::BITS - (2 * max_len - 1).leading_zeros()).max(8);
    let mut done = false;
    let mut probing = true;

    for _round in 0..64 {
        let n = 1usize << log_n;
        let t0 = Instant::now();
        ntt.extend_to(log_n, threads);
        let tb = &ntt;
        stats.t_tables += t0.elapsed().as_secs_f64();

        let r: Vec<u64> = (0..nvars).map(|_| rng.next()).collect();
        let built = product_table(
            f, g, &cf, &cg, &pf, &pg, r, log_n, tb, threads, probing, &mut stats,
        );
        let mut table = match built {
            Ok(table) => table,
            Err(empty) => {
                // Saturated: the output is much larger than the table. Enlarge and retry.
                stats.rounds.push(Round {
                    log_n,
                    direct: 0,
                    peeled: 0,
                    unresolved_buckets: n - empty,
                    empty_buckets: empty,
                });
                log_n = (log_n + 2).min(40);
                continue;
            }
        };
        probing = false;

        let t0 = Instant::now();
        remove_terms(&mut table, &known, layout, threads, false);
        stats.t_subtract += t0.elapsed().as_secs_f64();

        let t0 = Instant::now();
        let (found, empty) = scan_table(&mut table, layout, threads);
        stats.t_scan += t0.elapsed().as_secs_f64();

        if empty < 16 {
            // Saturated: the output is much larger than the table. Enlarge and retry.
            stats.rounds.push(Round {
                log_n,
                direct: 0,
                peeled: 0,
                unresolved_buckets: n - empty,
                empty_buckets: empty,
            });
            log_n = (log_n + 2).min(40);
            continue;
        }

        // Peel in waves: remove the newly found terms from every table, then look again at the
        // buckets this touched; some of them now hold a single term.
        let t0 = Instant::now();
        let direct = found.len();
        let before = known.len();
        // A heavily loaded table has almost no bucket with a single term: not worth keeping.
        let keep = empty as f64 >= opts.keep_empty_fraction * n as f64;
        let mut wave: Vec<(u64, u64)> = found.iter().map(|&(p, c, _)| (p, c)).collect();
        drop(found);
        tables.push(table);
        let cur = tables.len() - 1;
        // The scan already removed the first wave from the fresh table itself.
        let mut skip_newest = true;
        while !wave.is_empty() {
            known.extend_from_slice(&wave);
            let mut next: Vec<(u64, u64)> = Vec::new();
            let upto = if skip_newest { cur } else { tables.len() };
            skip_newest = false;
            for j in 0..upto {
                let touched = remove_terms(&mut tables[j], &wave, layout, threads, true);
                let (earlier, rest) = tables.split_at(j);
                next.extend(inspect_buckets(
                    &rest[0], earlier, &touched, layout, threads,
                ));
            }
            wave = next;
        }
        let recovered = known.len() - before;
        let newest = &tables[cur];
        let chunk = n.div_ceil(threads);
        let unresolved: usize = std::thread::scope(|scope| {
            let handles: Vec<_> = newest
                .plain
                .chunks(chunk)
                .zip(newest.weighted.chunks(chunk))
                .map(|(plain, weighted)| {
                    scope.spawn(move || {
                        plain
                            .iter()
                            .zip(weighted)
                            .filter(|(c, w)| **c != 0 || **w != 0)
                            .count()
                    })
                })
                .collect();
            handles.into_iter().map(|h| h.join().unwrap()).sum()
        });
        stats.t_peel += t0.elapsed().as_secs_f64();
        stats.rounds.push(Round {
            log_n,
            direct,
            peeled: recovered - direct,
            unresolved_buckets: unresolved,
            empty_buckets: empty,
        });
        if unresolved == 0 {
            done = true;
            break;
        }

        // Size of the next table, from the estimated number of unresolved terms. Every bucket
        // that is still nonzero holds at least two of them; the occupancy of the fresh table gives
        // a second estimate (as if the hash were random), which tends to be too high, so it is
        // capped: a table that is somewhat too small only costs a small extra round, while one
        // that is too large doubles the work.
        let held = n as f64 * (n as f64 / empty as f64).ln();
        let remaining = (held - recovered as f64)
            .min(opts.multiplicity_cap * unresolved as f64)
            .max(2.0 * unresolved as f64);
        let want = (opts.alpha * remaining).ceil().max(256.0) as usize;
        log_n = (usize::BITS - (want - 1).leading_zeros()).clamp(8, 40);
        if !keep {
            tables.pop();
        } else if tables.len() > opts.max_tables.max(1) {
            tables.remove(0);
        }
    }
    if !done {
        return Err(Error::TooManyRounds);
    }
    drop(tables);

    // Sort, merge and undo the scaling. A wrongly accepted term is cancelled later (the residual
    // is always exact), so equal exponents are merged and zeros dropped.
    let t0 = Instant::now();
    let mut inv_rhos = rhos.clone();
    batch_inv(&mut inv_rhos);
    let inv_scale = power_tables(&inv_rhos);
    let inv_scale = &inv_scale;
    let sorted = parallel_sort(known, threads);
    let pieces: Vec<(Vec<u32>, Vec<u64>)> = std::thread::scope(|scope| {
        let handles: Vec<_> = sorted
            .iter()
            .map(|part| {
                scope.spawn(move || {
                    let mut exps = Vec::with_capacity(part.len() * nvars);
                    let mut coeffs = Vec::with_capacity(part.len());
                    let mut i = 0;
                    while i < part.len() {
                        let p = part[i].0;
                        let mut c = part[i].1;
                        i += 1;
                        while i < part.len() && part[i].0 == p {
                            c = add(c, part[i].1);
                            i += 1;
                        }
                        if c == 0 {
                            continue;
                        }
                        layout.for_each_field(p, |j, ej| {
                            exps.push(ej as u32);
                            if ej != 0 {
                                c = mont(c, inv_scale[j][ej as usize]);
                            }
                        });
                        coeffs.push(c);
                    }
                    (exps, coeffs)
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let total: usize = pieces.iter().map(|p| p.1.len()).sum();
    let mut exps = vec![0u32; total * nvars];
    let mut coeffs = vec![0u64; total];
    std::thread::scope(|scope| {
        let (mut exps_rest, mut coeffs_rest) = (&mut exps[..], &mut coeffs[..]);
        for (e, c) in &pieces {
            let (e_dst, er) = exps_rest.split_at_mut(e.len());
            let (c_dst, cr) = coeffs_rest.split_at_mut(c.len());
            exps_rest = er;
            coeffs_rest = cr;
            scope.spawn(move || {
                e_dst.copy_from_slice(e);
                c_dst.copy_from_slice(c);
            });
        }
    });
    drop(pieces);
    let h = SparsePoly {
        nvars,
        exps,
        coeffs,
    };
    stats.t_sort += t0.elapsed().as_secs_f64();

    if opts.verify {
        let t0 = Instant::now();
        let point: Vec<u64> = (0..nvars).map(|_| rng.next() % Q).collect();
        let lhs = mul(f.evaluate(&point), g.evaluate(&point));
        let bounds: Vec<u32> = layout.bounds.iter().map(|b| *b as u32).collect();
        let ok = lhs == h.evaluate_bounded(&point, &bounds, threads);
        stats.t_verify += t0.elapsed().as_secs_f64();
        if !ok {
            return Err(Error::VerificationFailed);
        }
    }
    Ok((h, stats))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::poly::{add_constant, mul_naive, power_of_linear, random_poly};

    #[test]
    fn matches_naive_on_powers() {
        let f = power_of_linear(4, 5);
        let g = add_constant(&f, 1);
        let (h, _) = mul_sparse(&f, &g, &Options::default()).unwrap();
        assert_eq!(h, mul_naive(&f, &g));
    }

    #[test]
    fn matches_naive_on_random() {
        let mut rng = SplitMix(7);
        for (nvars, deg, terms) in [
            (3, 30, 200),
            (6, 8, 300),
            (10, 4, 150),
            (1, 1000, 100),
            (16, 9, 200),
            (3, 200000, 100),
        ] {
            let f = random_poly(nvars, deg, terms, &mut rng);
            let g = random_poly(nvars, deg, terms, &mut rng);
            for threads in [1, 3] {
                let opts = Options {
                    threads,
                    ..Options::default()
                };
                let (h, _) = mul_sparse(&f, &g, &opts).unwrap();
                assert_eq!(h, mul_naive(&f, &g));
            }
        }
    }

    #[test]
    fn handles_cancellation() {
        // (x - 1)(x^k + ... + 1) = x^{k+1} - 1: almost everything cancels.
        let k = 500u32;
        let f = SparsePoly::from_terms(1, vec![(vec![1], 1), (vec![0], Q - 1)]);
        let g = SparsePoly::from_terms(1, (0..=k).map(|i| (vec![i], 1)).collect());
        let (h, _) = mul_sparse(&f, &g, &Options::default()).unwrap();
        assert_eq!(h, mul_naive(&f, &g));
        assert_eq!(h.len(), 2);
    }
}
