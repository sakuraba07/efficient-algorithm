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
//!
//! For coefficients modulo an arbitrary `p`, the same computation carries the coefficients modulo
//! one or two further NTT primes along (plain convolutions only), and the integer product is
//! recovered by Chinese remaindering before the reduction modulo `p`.
#![allow(clippy::needless_range_loop)]
use crate::classical::{ModRing, NttRing, estimate_terms, mul_classical};
use crate::field::{MONT_R, P1, P2, P3, Prime, Q, add, batch_inv, batch_inv_mont, mont, mul, sub};
use crate::ntt::{Tables, reduce_2q_in};
use crate::poly::{SparsePoly, SplitMix};
use std::time::Instant;

/// Largest table length (as a power of two): limited by the 2-adicity of the NTT primes and by
/// the 32-bit bucket indices.
const MAX_LOG_N: u32 = 32;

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
    /// [`mul_auto`] uses the output-sensitive method when the estimated collision ratio
    /// `#f * #g / #(f g)` is at least this (times a factor for extra primes), and multiplies out
    /// all products otherwise.
    pub threshold: f64,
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
            threshold: 25.0,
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
    pub t_extra: f64,
    pub t_scan: f64,
    pub t_peel: f64,
    pub t_sort: f64,
    pub t_verify: f64,
    pub t_crt: f64,
    pub t_estimate: f64,
    pub t_classical: f64,
    /// Time to unpack the exponents of the result (classical method; included in `t_classical`).
    pub t_unpack: f64,
    /// Set by [`mul_auto`]: the method used and the estimated number of terms of the product.
    pub method: &'static str,
    pub estimated_terms: f64,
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
    /// The integer coefficients of the product may exceed the product of the three NTT primes.
    CoefficientsTooLarge { bits: u32 },
}

/// Packing of the exponent vectors of the product into one integer below `Q`. Variable 0 is the
/// most significant, so the integer order of packed exponents is the lexicographic order, and
/// packing is additive (no carries between variables, because every variable has room for the
/// largest exponent of the product).
///
/// The integer is a sequence of bit fields ("groups") of at most `group_bits` bits. A group holds
/// either several consecutive variables in mixed radix (radix `bound + 1` each), or a slice of
/// the bits of one variable that is too wide for a single group. Every map that is additive or
/// multiplicative in the exponents (the hash, the value of a monomial at a point) is then one
/// table lookup per group instead of one operation per variable.
pub(crate) struct Layout {
    bounds: Vec<u64>,
    groups: Vec<Group>,
    /// Total length of the lookup tables of all groups.
    table_len: usize,
    /// Every group holds exactly one whole variable.
    one_per_group: bool,
    /// Shift and mask of every group (used when `one_per_group`).
    fields: Vec<(u32, u64)>,
    /// Mixed radix digits of every value of every group of several variables.
    digits: Vec<u16>,
    /// Packed exponents are below this value.
    limit: u64,
}

struct Group {
    shift: u32,
    mask: u64,
    /// Values of the field are below this for valid exponents.
    size: u64,
    /// Offset of the group's lookup table.
    off: usize,
    /// Offset of the group's digits in `Layout::digits` (groups of several variables).
    digit_off: usize,
    kind: GroupKind,
}

enum GroupKind {
    /// Variables `first..first + count` in mixed radix, the first one most significant.
    Vars { first: usize, count: usize },
    /// Bits `off..` of the exponent of one variable.
    Slice { var: usize, off: u32 },
}

impl Layout {
    fn new(f: &SparsePoly, g: &SparsePoly) -> Result<Self, Error> {
        Self::from_degrees(&f.max_degrees(), &g.max_degrees())
    }

    /// Layout for the product of two polynomials with the given largest exponents per variable.
    pub(crate) fn from_degrees(df: &[u32], dg: &[u32]) -> Result<Self, Error> {
        let bounds: Vec<u64> = df
            .iter()
            .zip(dg)
            .map(|(a, b)| *a as u64 + *b as u64)
            .collect();
        // Small groups keep the tables in the first-level cache; larger ones waste fewer bits.
        let mut bits = 0;
        for group_bits in [11u32, 13, 16] {
            let (kinds, total) = Self::grouping(&bounds, group_bits);
            bits = total;
            if total <= 61 {
                return Ok(Self::with_groups(bounds, kinds));
            }
        }
        Err(Error::ExponentsTooWide { bits })
    }

    /// Greedy grouping of the variables; returns the groups (kind and width in bits, most
    /// significant first) and the total width.
    fn grouping(bounds: &[u64], group_bits: u32) -> (Vec<(GroupKind, u32, u64)>, u32) {
        let width = |size: u64| 64 - (size - 1).leading_zeros();
        let mut out: Vec<(GroupKind, u32, u64)> = Vec::new();
        // The open group: first variable, number of variables, product of the radices.
        let mut open: Option<(usize, usize, u64)> = None;
        let close = |open: &mut Option<(usize, usize, u64)>, out: &mut Vec<_>| {
            if let Some((first, count, size)) = open.take() {
                out.push((GroupKind::Vars { first, count }, width(size), size));
            }
        };
        for (j, &bound) in bounds.iter().enumerate() {
            let radix = bound + 1;
            if radix > 1 << group_bits {
                close(&mut open, &mut out);
                let w = 64 - bound.leading_zeros();
                let mut off = w;
                while off > 0 {
                    let b = if off % group_bits == 0 {
                        group_bits
                    } else {
                        off % group_bits
                    };
                    off -= b;
                    out.push((GroupKind::Slice { var: j, off }, b, 1 << b));
                }
                continue;
            }
            match &mut open {
                Some((_, count, size)) if *size * radix <= 1 << group_bits => {
                    *count += 1;
                    *size *= radix;
                }
                _ => {
                    close(&mut open, &mut out);
                    open = Some((j, 1, radix));
                }
            }
        }
        close(&mut open, &mut out);
        let total = out.iter().map(|g| g.1).sum();
        (out, total)
    }

    fn with_groups(bounds: Vec<u64>, kinds: Vec<(GroupKind, u32, u64)>) -> Self {
        let total: u32 = kinds.iter().map(|g| g.1).sum();
        let mut shift = total;
        let mut off = 0usize;
        let mut digits: Vec<u16> = Vec::new();
        let groups = kinds
            .into_iter()
            .map(|(kind, bits, size)| {
                shift -= bits;
                let digit_off = digits.len();
                if let GroupKind::Vars { first, count } = kind
                    && count > 1
                {
                    for v in 0..size {
                        let at = digits.len();
                        digits.resize(at + count, 0);
                        let mut rem = v;
                        for j in (first..first + count).rev() {
                            digits[at + j - first] = (rem % (bounds[j] + 1)) as u16;
                            rem /= bounds[j] + 1;
                        }
                    }
                }
                let group = Group {
                    shift,
                    mask: (1u64 << bits) - 1,
                    size,
                    off,
                    digit_off,
                    kind,
                };
                off += 1 << bits;
                group
            })
            .collect();
        let groups: Vec<Group> = groups;
        let one_per_group = groups.len() == bounds.len()
            && groups
                .iter()
                .enumerate()
                .all(|(j, g)| matches!(g.kind, GroupKind::Vars { first, count: 1 } if first == j));
        let fields = groups.iter().map(|g| (g.shift, g.mask)).collect();
        Layout {
            bounds,
            groups,
            one_per_group,
            fields,
            digits,
            table_len: off,
            limit: 1 << total,
        }
    }

    #[inline(always)]
    pub(crate) fn pack(&self, e: &[u32]) -> u64 {
        let mut p = 0u64;
        for g in &self.groups {
            let v = match g.kind {
                GroupKind::Vars { first, count } => {
                    (first..first + count).fold(0u64, |v, j| v * (self.bounds[j] + 1) + e[j] as u64)
                }
                GroupKind::Slice { var, off } => (e[var] as u64 >> off) & g.mask,
            };
            p |= v << g.shift;
        }
        p
    }

    /// Writes the exponent vector of a packed exponent to `out`.
    #[inline(always)]
    fn unpack(&self, p: u64, out: &mut [u32]) {
        if self.one_per_group {
            // One group per variable, in order: plain shifts and masks.
            for (o, &(shift, mask)) in out.iter_mut().zip(&self.fields) {
                *o = ((p >> shift) & mask) as u32;
            }
            return;
        }
        out.fill(0);
        for g in &self.groups {
            let v = (p >> g.shift) & g.mask;
            match g.kind {
                GroupKind::Vars { first, count } => {
                    if count == 1 {
                        out[first] = v as u32;
                    } else {
                        let at = g.digit_off + v as usize * count;
                        for (o, d) in out[first..first + count]
                            .iter_mut()
                            .zip(&self.digits[at..at + count])
                        {
                            *o = *d as u32;
                        }
                    }
                }
                GroupKind::Slice { var, off } => out[var] |= (v as u32) << off,
            }
        }
    }

    /// Lookup tables of a map from exponent vectors that is a product (by `combine`) of
    /// per-variable factors `elem(j, e_j)`, themselves multiplicative in `e_j`.
    fn tables<T: Copy>(
        &self,
        one: T,
        elem: impl Fn(usize, u64) -> T,
        combine: impl Fn(T, T) -> T,
    ) -> Vec<T> {
        let mut out = vec![one; self.table_len];
        for g in &self.groups {
            for v in 0..g.size {
                out[g.off + v as usize] = match g.kind {
                    GroupKind::Vars { first, count } => {
                        let mut rem = v;
                        let mut acc = one;
                        for j in (first..first + count).rev() {
                            let radix = self.bounds[j] + 1;
                            acc = combine(acc, elem(j, rem % radix));
                            rem /= radix;
                        }
                        acc
                    }
                    GroupKind::Slice { var, off } => elem(var, v << off),
                };
            }
        }
        out
    }

    /// Tables of the hash `e -> sum_j r_j e_j` (modulo a power of two, applied by the caller).
    fn hash_tables(&self, r: &[u64]) -> Vec<u64> {
        self.tables(0u64, |j, e| r[j].wrapping_mul(e), |a, b| a.wrapping_add(b))
    }

    /// Tables of the value of a monomial at `point`, in Montgomery form.
    fn power_tables<P: Prime>(&self, point: &[u64]) -> Vec<u64> {
        self.tables(
            P::to_mont(1),
            |j, e| P::to_mont(P::pow(point[j], e)),
            P::mont,
        )
    }

    /// `c` times the value of the monomial `p`, for tables from [`Layout::power_tables`].
    #[inline(always)]
    fn scale<P: Prime>(&self, p: u64, c: u64, tables: &[u64]) -> u64 {
        self.groups.iter().fold(c, |acc, g| {
            P::mont(acc, tables[g.off + ((p >> g.shift) & g.mask) as usize])
        })
    }

    /// Hash of a packed exponent, or `None` if it is not a possible exponent of the product.
    /// `tables` comes from [`Layout::hash_tables`].
    #[inline(always)]
    fn hash_checked(&self, p: u64, tables: &[u64], mask: u64) -> Option<u64> {
        if p >= self.limit {
            return None;
        }
        let mut h = 0u64;
        let mut ok = true;
        for g in &self.groups {
            let v = (p >> g.shift) & g.mask;
            ok &= v < g.size;
            h = h.wrapping_add(tables[g.off + v as usize]);
        }
        if ok { Some(h & mask) } else { None }
    }

    #[inline(always)]
    fn hash(&self, p: u64, tables: &[u64], mask: u64) -> u64 {
        let mut h = 0u64;
        for g in &self.groups {
            h = h.wrapping_add(tables[g.off + ((p >> g.shift) & g.mask) as usize]);
        }
        h & mask
    }
}

/// Moduli of the extra coefficient images (see [`Term`]).
const EXTRA_Q: [u64; 2] = [P2::Q, P3::Q];

#[inline(always)]
fn sub_mod(a: u64, b: u64, q: u64) -> u64 {
    if a >= b { a - b } else { a + q - b }
}

#[inline(always)]
fn add_mod(a: u64, b: u64, q: u64) -> u64 {
    let s = a + b;
    if s >= q { s - q } else { s }
}

/// A term of the product: packed exponent `p`, coefficient `c` in the default field (scaled, see
/// `mul_core`), and the coefficient modulo `E` further primes. The extra images ride along
/// with every table operation, which is linear, so they need no exponent recovery of their own.
#[derive(Clone, Copy)]
struct Term<const E: usize> {
    p: u64,
    c: u64,
    x: [u64; E],
}

/// One hashed image of the residual product: bucket `i` holds the sum of `c` (in `plain`), of
/// `c * e` (in `weighted`) and of the extra coefficient images over the not yet recovered terms
/// `c x^e` whose hash is `i`.
struct Table<const E: usize> {
    plain: Vec<u64>,
    weighted: Vec<u64>,
    extra: [Vec<u64>; E],
    r: Vec<u64>,
    mask: u64,
}

impl<const E: usize> Table<E> {
    /// Splits the extra arrays into per-thread chunks of `span` buckets.
    fn extra_chunks(extra: &mut [Vec<u64>; E], span: usize, count: usize) -> Vec<Vec<&mut [u64]>> {
        let mut out: Vec<Vec<&mut [u64]>> = (0..count).map(|_| Vec::with_capacity(E)).collect();
        for e in extra.iter_mut() {
            for (t, chunk) in e.chunks_mut(span).enumerate() {
                out[t].push(chunk);
            }
        }
        out
    }
}

/// The two inputs, packed: exponents as integers (see [`Layout`]), coefficients modulo the default
/// prime (scaled) and modulo the extra primes.
struct Inputs<'a, const E: usize> {
    pf: &'a [u64],
    pg: &'a [u64],
    cf: &'a [u64],
    cg: &'a [u64],
    xf: [&'a [u64]; E],
    xg: [&'a [u64]; E],
}

/// Transform tables of all the fields in use.
struct Ntt {
    t1: Tables<P1>,
    t2: Tables<P2>,
    t3: Tables<P3>,
}

/// Pointwise products in the transform domain: `a <- a * b` and, if given, `a1 <- a1 * b + a * b1`
/// (results carry a Montgomery factor).
fn pointwise<P: Prime>(
    a: &mut [u64],
    a1: Option<&mut [u64]>,
    b: &[u64],
    b1: &[u64],
    threads: usize,
) {
    let chunk = a.len().div_ceil(threads.max(1)).max(1);
    match a1 {
        None => crate::par::scope(|scope| {
            for (a, b) in a.chunks_mut(chunk).zip(b.chunks(chunk)) {
                scope.spawn(move || {
                    for (x, y) in a.iter_mut().zip(b) {
                        *x = P::mont(reduce_2q_in::<P>(*x), reduce_2q_in::<P>(*y));
                    }
                });
            }
        }),
        Some(a1) => crate::par::scope(|scope| {
            for ((a, a1), (b, b1)) in a
                .chunks_mut(chunk)
                .zip(a1.chunks_mut(chunk))
                .zip(b.chunks(chunk).zip(b1.chunks(chunk)))
            {
                scope.spawn(move || {
                    for i in 0..a.len() {
                        let (x, x1) = (reduce_2q_in::<P>(a[i]), reduce_2q_in::<P>(a1[i]));
                        let (y, y1) = (reduce_2q_in::<P>(b[i]), reduce_2q_in::<P>(b1[i]));
                        a[i] = P::mont(x, y);
                        a1[i] = P::add(P::mont(x1, y), P::mont(x, y1));
                    }
                });
            }
        }),
    }
}

/// Cyclic product of two hashed coefficient images in the field `P`.
fn plain_product<P: Prime>(
    tb: &Tables<P>,
    idx_f: &[u32],
    cf: &[u64],
    idx_g: &[u32],
    cg: &[u64],
    n: usize,
    threads: usize,
) -> Vec<u64> {
    let hf: Vec<(u32, u64)> = idx_f.iter().copied().zip(cf.iter().copied()).collect();
    let hg: Vec<(u32, u64)> = idx_g.iter().copied().zip(cg.iter().copied()).collect();
    let (mut a, mut b) = (vec![0u64; n], vec![0u64; n]);
    tb.forward_sparse(&mut a, &hf, threads);
    tb.forward_sparse(&mut b, &hg, threads);
    pointwise::<P>(&mut a, None, &b, &[], threads);
    drop(b);
    tb.inverse_par(&mut a, P::MONT_R, threads);
    a
}

/// Builds the table of the full product `f * g` for the hash `r` (length `2^log_n`).
///
/// With `probe`, the plain product is computed first and the function returns `Err(empty)` if
/// fewer than 16 buckets are empty (the table is too small to be useful), before spending the
/// rest of the work.
#[allow(clippy::too_many_arguments)]
fn product_table<const E: usize>(
    input: &Inputs<E>,
    layout: &Layout,
    r: Vec<u64>,
    log_n: u32,
    ntt: &Ntt,
    threads: usize,
    probe: bool,
    stats: &mut Stats,
) -> Result<Table<E>, usize> {
    let n = 1usize << log_n;
    let mask = (n - 1) as u64;
    let tb = &ntt.t1;
    let t0 = Instant::now();
    let idx_f: Vec<u32> = input
        .pf
        .iter()
        .map(|&p| layout.hash(p, &r, mask) as u32)
        .collect();
    let idx_g: Vec<u32> = input
        .pg
        .iter()
        .map(|&p| layout.hash(p, &r, mask) as u32)
        .collect();
    let hashed = |idx: &[u32], c: &[u64], p: Option<&[u64]>| -> Vec<(u32, u64)> {
        match p {
            None => idx.iter().copied().zip(c.iter().copied()).collect(),
            Some(p) => idx
                .iter()
                .zip(c.iter().zip(p))
                .map(|(&i, (&c, &p))| (i, mul(c, p)))
                .collect(),
        }
    };
    let (hf, hg) = (
        hashed(&idx_f, input.cf, None),
        hashed(&idx_g, input.cg, None),
    );
    let hf1 = hashed(&idx_f, input.cf, Some(input.pf));
    let hg1 = hashed(&idx_g, input.cg, Some(input.pg));
    let (mut a, mut b) = (vec![0u64; n], vec![0u64; n]);
    let (mut a1, mut b1) = (vec![0u64; n], vec![0u64; n]);
    stats.t_fill += t0.elapsed().as_secs_f64();

    let plain = if probe {
        // The output size is still unknown: decide on the plain product alone.
        let t0 = Instant::now();
        tb.forward_sparse(&mut a, &hf, threads);
        tb.forward_sparse(&mut b, &hg, threads);
        stats.t_forward += t0.elapsed().as_secs_f64();
        let t0 = Instant::now();
        let mut c = a.clone();
        pointwise::<P1>(&mut c, None, &b, &[], threads);
        tb.inverse_par(&mut c, MONT_R, threads);
        stats.t_inverse += t0.elapsed().as_secs_f64();
        let empty = c.iter().filter(|x| **x == 0).count();
        if empty < 16 {
            return Err(empty);
        }
        let t0 = Instant::now();
        tb.forward_sparse(&mut a1, &hf1, threads);
        tb.forward_sparse(&mut b1, &hg1, threads);
        stats.t_forward += t0.elapsed().as_secs_f64();
        let t0 = Instant::now();
        pointwise::<P1>(&mut a, Some(&mut a1), &b, &b1, threads);
        drop(a);
        drop(b);
        drop(b1);
        tb.inverse_par(&mut a1, MONT_R, threads);
        stats.t_inverse += t0.elapsed().as_secs_f64();
        c
    } else {
        let t0 = Instant::now();
        // One transform after another, each on all threads: the load stays even for every
        // thread count.
        tb.forward_sparse(&mut a, &hf, threads);
        tb.forward_sparse(&mut a1, &hf1, threads);
        tb.forward_sparse(&mut b, &hg, threads);
        tb.forward_sparse(&mut b1, &hg1, threads);
        stats.t_forward += t0.elapsed().as_secs_f64();

        let t0 = Instant::now();
        pointwise::<P1>(&mut a, Some(&mut a1), &b, &b1, threads);
        drop(b);
        drop(b1);
        stats.t_pointwise += t0.elapsed().as_secs_f64();

        let t0 = Instant::now();
        tb.inverse_par(&mut a, MONT_R, threads);
        tb.inverse_par(&mut a1, MONT_R, threads);
        stats.t_inverse += t0.elapsed().as_secs_f64();
        a
    };

    // Coefficient images modulo the extra primes: plain products only.
    let t0 = Instant::now();
    let extra: [Vec<u64>; E] = std::array::from_fn(|k| {
        let (xf, xg) = (input.xf[k], input.xg[k]);
        if k == 0 {
            plain_product::<P2>(&ntt.t2, &idx_f, xf, &idx_g, xg, n, threads)
        } else {
            plain_product::<P3>(&ntt.t3, &idx_f, xf, &idx_g, xg, n, threads)
        }
    });
    stats.t_extra += t0.elapsed().as_secs_f64();
    Ok(Table {
        plain,
        weighted: a1,
        extra,
        r,
        mask,
    })
}

/// A term to remove from a table: (bucket, c, c * p, extra images).
type Entry<const E: usize> = (u32, u64, u64, [u64; E]);

/// Removes `terms` from a table. With `collect`, returns the buckets it touched that are still
/// nonzero (without duplicates, as long as `terms` fits in one batch; otherwise a bucket can
/// appear once per batch, which is harmless).
///
/// Large batches are first partitioned by bucket range, so that the updates of one partition stay
/// in cache; each thread then owns a contiguous range of partitions.
fn remove_terms<const E: usize>(
    table: &mut Table<E>,
    terms: &[Term<E>],
    layout: &Layout,
    threads: usize,
    collect: bool,
    scratch: &mut Vec<Vec<Vec<Entry<E>>>>,
) -> Vec<u32> {
    let n = table.plain.len();
    let log_n = n.trailing_zeros();
    let (r, mask) = (&table.r, table.mask);
    let mut touched = Vec::new();
    if terms.len() < 1 << 14 || log_n <= 16 {
        for t in terms {
            let i = layout.hash(t.p, r, mask) as usize;
            table.plain[i] = sub(table.plain[i], t.c);
            table.weighted[i] = sub(table.weighted[i], mul(t.c, t.p));
            for k in 0..E {
                table.extra[k][i] = sub_mod(table.extra[k][i], t.x[k], EXTRA_Q[k]);
            }
            if collect && table.plain[i] != 0 {
                touched.push(i as u32);
            }
        }
        touched.sort_unstable();
        touched.dedup();
        return touched;
    }
    let threads = threads.max(1);
    // Partitions of at most 2^15 buckets, and at least four per thread for an even load.
    let per_thread_bits = usize::BITS - (4 * threads - 1).leading_zeros();
    let part_bits = (log_n - 15).max(per_thread_bits).min(10);
    let parts = 1usize << part_bits;
    let shift = log_n - part_bits;
    let parts_per_thread = parts.div_ceil(threads);
    let span = parts_per_thread << shift;
    for batch in terms.chunks(1 << 22) {
        let chunk = batch.len().div_ceil(threads);
        // The partition buffers are kept between calls: fresh memory for every wave costs
        // page faults, which do not scale with the number of threads.
        if scratch.len() < threads {
            scratch.resize_with(threads, Vec::new);
        }
        for local in scratch.iter_mut() {
            local.resize_with(parts.max(local.len()), Vec::new);
            local.iter_mut().for_each(Vec::clear);
        }
        crate::par::scope(|scope| {
            for (part, local) in batch.chunks(chunk).zip(scratch.iter_mut()) {
                scope.spawn(move || {
                    for t in part {
                        let i = layout.hash(t.p, r, mask);
                        local[(i >> shift) as usize].push((i as u32, t.c, mul(t.c, t.p), t.x));
                    }
                });
            }
        });
        let buffers: &Vec<Vec<Vec<Entry<E>>>> = scratch;
        let count = n.div_ceil(span);
        let extras = Table::<E>::extra_chunks(&mut table.extra, span, count);
        let found: Vec<Vec<u32>> = crate::par::scope(|scope| {
            let handles: Vec<_> = table
                .plain
                .chunks_mut(span)
                .zip(table.weighted.chunks_mut(span))
                .zip(extras)
                .enumerate()
                .map(|(t, ((plain, weighted), mut extra))| {
                    scope.spawn(move || {
                        let lo = t * span;
                        let mut touched = Vec::new();
                        // Buckets of the current partition that were touched (one bit each).
                        let mut seen = vec![0u64; if collect { 1 << (shift - 6) } else { 0 }];
                        let first = t * parts_per_thread;
                        for k in first..(first + parts_per_thread).min(parts) {
                            let part_lo = k << shift;
                            for local in buffers {
                                for &(i, c, cp, x) in &local[k] {
                                    let j = i as usize - lo;
                                    plain[j] = sub(plain[j], c);
                                    weighted[j] = sub(weighted[j], cp);
                                    for e in 0..E {
                                        extra[e][j] = sub_mod(extra[e][j], x[e], EXTRA_Q[e]);
                                    }
                                    if collect {
                                        let b = i as usize - part_lo;
                                        seen[b >> 6] |= 1 << (b & 63);
                                    }
                                }
                            }
                            // Each touched bucket once, in increasing order.
                            for (w, word) in seen.iter_mut().enumerate() {
                                let mut bits = std::mem::take(word);
                                while bits != 0 {
                                    let i = part_lo + (w << 6) + bits.trailing_zeros() as usize;
                                    bits &= bits - 1;
                                    if plain[i - lo] != 0 {
                                        touched.push(i as u32);
                                    }
                                }
                            }
                        }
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

/// Scans a table: removes the terms sitting alone in a bucket from it and returns them, plus the
/// number of buckets that were empty.
fn scan_table<const E: usize>(
    table: &mut Table<E>,
    layout: &Layout,
    threads: usize,
) -> (Vec<Term<E>>, usize) {
    let n = table.plain.len();
    let chunk = n.div_ceil(threads.max(1));
    let (r, mask) = (&table.r, table.mask);
    let extras = Table::<E>::extra_chunks(&mut table.extra, chunk, n.div_ceil(chunk));
    let parts: Vec<(Vec<Term<E>>, usize)> = crate::par::scope(|scope| {
        let handles: Vec<_> = table
            .plain
            .chunks_mut(chunk)
            .zip(table.weighted.chunks_mut(chunk))
            .zip(extras)
            .enumerate()
            .map(|(k, ((plain, weighted), mut extra))| {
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
                            if layout.hash_checked(p, r, mask) == Some((lo + i) as u64) {
                                let x = std::array::from_fn(|e| std::mem::take(&mut extra[e][i]));
                                found.push(Term { p, c: plain[i], x });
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
fn inspect_buckets<const E: usize>(
    table: &Table<E>,
    earlier: &[Table<E>],
    buckets: &[u32],
    layout: &Layout,
    threads: usize,
) -> Vec<Term<E>> {
    let threads = if buckets.len() < 4096 {
        1
    } else {
        threads.max(1)
    };
    let chunk = buckets.len().div_ceil(threads).max(1);
    let parts: Vec<Vec<Term<E>>> = crate::par::scope(|scope| {
        let handles: Vec<_> = buckets
            .chunks(chunk)
            .map(|part| {
                scope.spawn(move || {
                    let mut found = Vec::new();
                    let mut invs: Vec<u64> = Vec::with_capacity(4096);
                    let mut scratch: Vec<u64> = Vec::with_capacity(4096);
                    // Candidates of a block: (bucket, exponent, coefficient, weighted sum).
                    let mut cand: Vec<(u32, u64, u64, u64)> = Vec::with_capacity(4096);
                    let mut slots: Vec<u32> = Vec::with_capacity(4096);
                    let mut dup: Vec<bool> = Vec::with_capacity(4096);
                    for block in part.chunks(4096) {
                        invs.clear();
                        invs.extend(block.iter().map(|&i| table.plain[i as usize].max(1)));
                        batch_inv_mont(&mut invs, &mut scratch);
                        cand.clear();
                        for (&i, &ci) in block.iter().zip(&invs) {
                            let c = table.plain[i as usize];
                            if c == 0 {
                                continue;
                            }
                            let cp = table.weighted[i as usize];
                            let p = mont(cp, ci);
                            if layout.hash_checked(p, &table.r, table.mask) == Some(i as u64) {
                                cand.push((i, p, c, cp));
                            }
                        }
                        // The lookups in the earlier tables are cache misses: keep that loop
                        // small, so that many of them are in flight at once.
                        dup.clear();
                        dup.resize(cand.len(), false);
                        for t in earlier {
                            slots.clear();
                            slots
                                .extend(cand.iter().map(|c| layout.hash(c.1, &t.r, t.mask) as u32));
                            for ((d, &k), c) in dup.iter_mut().zip(&slots).zip(&cand) {
                                *d |= t.plain[k as usize] == c.2 && t.weighted[k as usize] == c.3;
                            }
                        }
                        for (&(i, p, c, _), &d) in cand.iter().zip(&dup) {
                            if !d {
                                let x = std::array::from_fn(|e| table.extra[e][i as usize]);
                                found.push(Term { p, c, x });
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
fn parallel_sort<const E: usize>(known: Vec<Term<E>>, parts: usize) -> Vec<Vec<Term<E>>> {
    if parts <= 1 || known.len() < 1 << 16 {
        let mut k = known;
        k.sort_unstable_by_key(|t| std::cmp::Reverse(t.p));
        return vec![k];
    }
    let mut sample: Vec<u64> = known
        .iter()
        .step_by(known.len() / 4096)
        .map(|t| t.p)
        .collect();
    sample.sort_unstable_by(|x, y| y.cmp(x));
    // Splitter j is the smallest key of part j (parts are in decreasing key order).
    let splitters: Vec<u64> = (1..parts)
        .map(|j| sample[j * sample.len() / parts])
        .collect();
    let splitters = &splitters;
    let chunk = known.len().div_ceil(parts);
    let local: Vec<Vec<Vec<Term<E>>>> = crate::par::scope(|scope| {
        let handles: Vec<_> = known
            .chunks(chunk)
            .map(|part| {
                scope.spawn(move || {
                    let mut buckets: Vec<Vec<Term<E>>> = (0..parts)
                        .map(|_| Vec::with_capacity(part.len() / parts * 5 / 4 + 16))
                        .collect();
                    for &t in part {
                        buckets[splitters.partition_point(|&s| s > t.p)].push(t);
                    }
                    buckets
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    drop(known);
    let local = &local;
    crate::par::scope(|scope| {
        let handles: Vec<_> = (0..parts)
            .map(|j| {
                scope.spawn(move || {
                    let mut all: Vec<Term<E>> =
                        Vec::with_capacity(local.iter().map(|l| l[j].len()).sum());
                    for l in local {
                        all.extend_from_slice(&l[j]);
                    }
                    all.sort_unstable_by_key(|t| std::cmp::Reverse(t.p));
                    all
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    })
}

/// Concatenates per-thread pieces into one vector, copying in parallel.
fn concat_parallel<T: Copy + Default + Send + Sync>(pieces: &[Vec<T>]) -> Vec<T> {
    let total: usize = pieces.iter().map(|p| p.len()).sum();
    let mut out = vec![T::default(); total];
    crate::par::scope(|scope| {
        let mut rest = &mut out[..];
        for piece in pieces {
            let (dst, r) = rest.split_at_mut(piece.len());
            rest = r;
            scope.spawn(move || dst.copy_from_slice(piece));
        }
    });
    out
}

/// Value of a polynomial given by packed exponents and coefficients in the field `P`.
fn eval_packed<P: Prime>(
    layout: &Layout,
    packed: &[u64],
    coeffs: &[u64],
    point: &[u64],
    threads: usize,
) -> u64 {
    if packed.is_empty() {
        return 0;
    }
    let tables = layout.power_tables::<P>(point);
    let tables = &tables;
    let chunk = packed.len().div_ceil(threads.max(1));
    let partial: Vec<u64> = crate::par::scope(|scope| {
        let handles: Vec<_> = packed
            .chunks(chunk)
            .zip(coeffs.chunks(chunk))
            .map(|(packed, coeffs)| {
                scope.spawn(move || {
                    let mut total = 0u64;
                    for (&p, &c) in packed.iter().zip(coeffs) {
                        total = P::add(total, layout.scale::<P>(p, c, tables));
                    }
                    total
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    partial.into_iter().fold(0, P::add)
}

/// Checks `f * g = h` at a random point of the field `P`.
#[allow(clippy::too_many_arguments)]
fn check_product<P: Prime>(
    layout: &Layout,
    pf: &[u64],
    cf: &[u64],
    pg: &[u64],
    cg: &[u64],
    ph: &[u64],
    ch: &[u64],
    rng: &mut SplitMix,
    threads: usize,
) -> bool {
    let point: Vec<u64> = layout.bounds.iter().map(|_| rng.next() % P::Q).collect();
    let lhs = P::mul(
        eval_packed::<P>(layout, pf, cf, &point, threads),
        eval_packed::<P>(layout, pg, cg, &point, threads),
    );
    lhs == eval_packed::<P>(layout, ph, ch, &point, threads)
}

/// The product in packed form: exponents (sorted, largest first), coefficients in the default
/// field and modulo the extra primes.
pub(crate) struct Packed<const E: usize> {
    pub(crate) exps: Vec<u64>,
    pub(crate) coeffs: Vec<u64>,
    pub(crate) extra: [Vec<u64>; E],
}

/// Core of the multiplication. `pf`, `pg` are packed exponents; `cf`, `cg` the coefficients in the
/// default field; `xf`, `xg` their images modulo the extra primes.
#[allow(clippy::too_many_arguments)]
pub(crate) fn mul_core<const E: usize>(
    layout: &Layout,
    pf: &[u64],
    pg: &[u64],
    cf: &[u64],
    cg: &[u64],
    xf: [&[u64]; E],
    xg: [&[u64]; E],
    opts: &Options,
    stats: &mut Stats,
) -> Result<Packed<E>, Error> {
    let nvars = layout.bounds.len();
    let threads = opts.threads.max(1);
    let mut rng = SplitMix(opts.seed);

    // Substitute x_j -> rho_j x_j with random rho_j (in the default field only). Coefficients of
    // distinct terms then look independent, so a bucket holding several terms does not pass for a
    // single term (with structured coefficients, e.g. two equal ones, the quotient would be the
    // average exponent).
    let t0 = Instant::now();
    let rhos: Vec<u64> = (0..nvars).map(|_| 1 + rng.next() % (Q - 1)).collect();
    let scale = layout.power_tables::<P1>(&rhos);
    let scaled = |packed: &[u64], coeffs: &[u64]| -> Vec<u64> {
        packed
            .iter()
            .zip(coeffs)
            .map(|(&p, &c)| layout.scale::<P1>(p, c, &scale))
            .collect()
    };
    let (sf, sg) = (scaled(pf, cf), scaled(pg, cg));
    stats.t_scale += t0.elapsed().as_secs_f64();
    let input = Inputs {
        pf,
        pg,
        cf: &sf,
        cg: &sg,
        xf,
        xg,
    };

    let mut ntt = Ntt {
        t1: Tables::new(1, 1),
        t2: Tables::new(1, 1),
        t3: Tables::new(1, 1),
    };
    let mut tables: Vec<Table<E>> = Vec::new();
    let mut scratch: Vec<Vec<Vec<Entry<E>>>> = Vec::new();
    let mut known: Vec<Term<E>> = Vec::new();
    let max_len = pf.len().max(pg.len());
    let mut log_n = (usize::BITS - (2 * max_len - 1).leading_zeros()).max(8);
    let mut done = false;
    let mut probing = true;

    for _round in 0..64 {
        let n = 1usize << log_n;
        let t0 = Instant::now();
        ntt.t1.extend_to(log_n, threads);
        if E >= 1 {
            ntt.t2.extend_to(log_n, threads);
        }
        if E >= 2 {
            ntt.t3.extend_to(log_n, threads);
        }
        stats.t_tables += t0.elapsed().as_secs_f64();

        let r: Vec<u64> = (0..nvars).map(|_| rng.next()).collect();
        let r = layout.hash_tables(&r);
        let built = product_table(&input, layout, r, log_n, &ntt, threads, probing, stats);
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
                log_n = (log_n + 2).min(MAX_LOG_N);
                continue;
            }
        };
        probing = false;

        let t0 = Instant::now();
        remove_terms(&mut table, &known, layout, threads, false, &mut scratch);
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
            // The scan removed what it found from this table only; keep those terms.
            known.extend_from_slice(&found);
            for t in tables.iter_mut() {
                remove_terms(t, &found, layout, threads, false, &mut scratch);
            }
            log_n = (log_n + 2).min(MAX_LOG_N);
            continue;
        }

        // Peel in waves: remove the newly found terms from every table, then look again at the
        // buckets this touched; some of them now hold a single term.
        let t0 = Instant::now();
        let direct = found.len();
        let before = known.len();
        // A heavily loaded table has almost no bucket with a single term: not worth keeping.
        let keep = empty as f64 >= opts.keep_empty_fraction * n as f64;
        let mut wave = found;
        tables.push(table);
        let cur = tables.len() - 1;
        // The scan already removed the first wave from the fresh table itself.
        let mut skip_newest = true;
        while !wave.is_empty() {
            known.extend_from_slice(&wave);
            let mut next: Vec<Term<E>> = Vec::new();
            let upto = if skip_newest { cur } else { tables.len() };
            skip_newest = false;
            for j in 0..upto {
                let touched =
                    remove_terms(&mut tables[j], &wave, layout, threads, true, &mut scratch);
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
        let unresolved: usize = crate::par::scope(|scope| {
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
        log_n = (usize::BITS - (want - 1).leading_zeros()).clamp(8, MAX_LOG_N);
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
    // is always exact, in every field), so equal exponents are merged and zeros dropped.
    let t0 = Instant::now();
    let mut inv_rhos = rhos.clone();
    batch_inv(&mut inv_rhos);
    let inv_scale = layout.power_tables::<P1>(&inv_rhos);
    let inv_scale = &inv_scale;
    let sorted = parallel_sort(known, threads);
    type Piece<const E: usize> = (Vec<u64>, Vec<u64>, [Vec<u64>; E]);
    let pieces: Vec<Piece<E>> = crate::par::scope(|scope| {
        let handles: Vec<_> = sorted
            .iter()
            .map(|part| {
                scope.spawn(move || {
                    let mut exps = Vec::with_capacity(part.len());
                    let mut coeffs = Vec::with_capacity(part.len());
                    let mut extra: [Vec<u64>; E] =
                        std::array::from_fn(|_| Vec::with_capacity(part.len()));
                    let mut i = 0;
                    while i < part.len() {
                        let Term { p, mut c, mut x } = part[i];
                        i += 1;
                        while i < part.len() && part[i].p == p {
                            c = add(c, part[i].c);
                            for k in 0..E {
                                x[k] = add_mod(x[k], part[i].x[k], EXTRA_Q[k]);
                            }
                            i += 1;
                        }
                        if c == 0 && x.iter().all(|v| *v == 0) {
                            continue;
                        }
                        c = layout.scale::<P1>(p, c, inv_scale);
                        exps.push(p);
                        coeffs.push(c);
                        for k in 0..E {
                            extra[k].push(x[k]);
                        }
                    }
                    (exps, coeffs, extra)
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    drop(sorted);
    let (mut e_parts, mut c_parts) = (Vec::new(), Vec::new());
    let mut x_parts: [Vec<Vec<u64>>; E] = std::array::from_fn(|_| Vec::new());
    for (e, c, x) in pieces {
        e_parts.push(e);
        c_parts.push(c);
        for (k, xk) in x.into_iter().enumerate() {
            x_parts[k].push(xk);
        }
    }
    let product = Packed {
        exps: concat_parallel(&e_parts),
        coeffs: concat_parallel(&c_parts),
        extra: std::array::from_fn(|k| concat_parallel(&x_parts[k])),
    };
    stats.t_sort += t0.elapsed().as_secs_f64();

    if opts.verify {
        let t0 = Instant::now();
        let h = &product;
        let mut ok = check_product::<P1>(
            layout, pf, cf, pg, cg, &h.exps, &h.coeffs, &mut rng, threads,
        );
        for k in 0..E {
            let (xh, r) = (&h.extra[k], &mut rng);
            ok &= if k == 0 {
                check_product::<P2>(layout, pf, xf[k], pg, xg[k], &h.exps, xh, r, threads)
            } else {
                check_product::<P3>(layout, pf, xf[k], pg, xg[k], &h.exps, xh, r, threads)
            };
        }
        stats.t_verify += t0.elapsed().as_secs_f64();
        if !ok {
            return Err(Error::VerificationFailed);
        }
    }
    Ok(product)
}

/// Unpacks sorted packed exponents into exponent vectors (in parallel).
pub(crate) fn unpack_exponents(layout: &Layout, packed: &[u64], threads: usize) -> Vec<u32> {
    let nvars = layout.bounds.len();
    let mut exps = vec![0u32; packed.len() * nvars];
    let chunk = packed.len().div_ceil(threads.max(1)).max(1);
    crate::par::scope(|scope| {
        for (dst, src) in exps.chunks_mut(chunk * nvars).zip(packed.chunks(chunk)) {
            scope.spawn(move || {
                for (out, &p) in dst.chunks_exact_mut(nvars).zip(src) {
                    layout.unpack(p, out);
                }
            });
        }
    });
    exps
}

/// Product of two sparse polynomials over the default field (coefficients modulo [`Q`]; terms
/// sorted lexicographically, largest first).
pub fn mul_sparse(
    f: &SparsePoly,
    g: &SparsePoly,
    opts: &Options,
) -> Result<(SparsePoly, Stats), Error> {
    crate::par::with_threads(opts.threads, || mul_sparse_impl(f, g, opts))
}

fn mul_sparse_impl(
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
    let pf: Vec<u64> = f.exps.chunks_exact(nvars).map(|e| layout.pack(e)).collect();
    let pg: Vec<u64> = g.exps.chunks_exact(nvars).map(|e| layout.pack(e)).collect();
    let h = mul_core::<0>(
        &layout,
        &pf,
        &pg,
        &f.coeffs,
        &g.coeffs,
        [],
        [],
        opts,
        &mut stats,
    )?;
    let t0 = Instant::now();
    let exps = unpack_exponents(&layout, &h.exps, opts.threads);
    stats.t_sort += t0.elapsed().as_secs_f64();
    Ok((
        SparsePoly {
            nvars,
            exps,
            coeffs: h.coeffs,
        },
        stats,
    ))
}

/// Product of two sparse polynomials with coefficients modulo an arbitrary `p` (inputs reduced).
///
/// The product is computed over the integers, modulo two or three NTT primes at once, and then
/// reduced modulo `p`: the integer coefficients are below `min(#f, #g) * (p - 1)^2`, which must be
/// below the product of the primes (about `2^124` for two, `2^186` for three).
pub fn mul_sparse_mod(
    f: &SparsePoly,
    g: &SparsePoly,
    p: u64,
    opts: &Options,
) -> Result<(SparsePoly, Stats), Error> {
    crate::par::with_threads(opts.threads, || mul_sparse_mod_impl(f, g, p, opts))
}

fn mul_sparse_mod_impl(
    f: &SparsePoly,
    g: &SparsePoly,
    p: u64,
    opts: &Options,
) -> Result<(SparsePoly, Stats), Error> {
    assert_eq!(f.nvars, g.nvars);
    assert!(p >= 2);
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
    let pf: Vec<u64> = f.exps.chunks_exact(nvars).map(|e| layout.pack(e)).collect();
    let pg: Vec<u64> = g.exps.chunks_exact(nvars).map(|e| layout.pack(e)).collect();
    let reduce = |c: &[u64], q: u64| -> Vec<u64> { c.iter().map(|&c| c % q).collect() };
    let (f1, g1) = (reduce(&f.coeffs, Q), reduce(&g.coeffs, Q));
    let (f2, g2) = (reduce(&f.coeffs, P2::Q), reduce(&g.coeffs, P2::Q));
    // Bits of the largest possible integer coefficient (rounded up).
    let bits = 2.0 * ((p - 1).max(1) as f64).log2() + (f.len().min(g.len()) as f64).log2() + 0.01;
    let threads = opts.threads.max(1);
    let (packed, coeffs) = if bits < 123.9 {
        let h = mul_core::<1>(&layout, &pf, &pg, &f1, &g1, [&f2], [&g2], opts, &mut stats)?;
        let t0 = Instant::now();
        let coeffs = crt_reduce(&h.coeffs, [&h.extra[0]], p, threads);
        stats.t_crt += t0.elapsed().as_secs_f64();
        (h.exps, coeffs)
    } else if bits < 185.9 {
        let (f3, g3) = (reduce(&f.coeffs, P3::Q), reduce(&g.coeffs, P3::Q));
        let h = mul_core::<2>(
            &layout,
            &pf,
            &pg,
            &f1,
            &g1,
            [&f2, &f3],
            [&g2, &g3],
            opts,
            &mut stats,
        )?;
        let t0 = Instant::now();
        let coeffs = crt_reduce(&h.coeffs, [&h.extra[0], &h.extra[1]], p, threads);
        stats.t_crt += t0.elapsed().as_secs_f64();
        (h.exps, coeffs)
    } else {
        return Err(Error::CoefficientsTooLarge {
            bits: bits.ceil() as u32,
        });
    };
    // Coefficients that vanish modulo p are dropped.
    let t0 = Instant::now();
    let (packed, coeffs): (Vec<u64>, Vec<u64>) = packed
        .into_iter()
        .zip(coeffs)
        .filter(|(_, c)| *c != 0)
        .unzip();
    let exps = unpack_exponents(&layout, &packed, threads);
    stats.t_sort += t0.elapsed().as_secs_f64();
    Ok((
        SparsePoly {
            nvars,
            exps,
            coeffs,
        },
        stats,
    ))
}

/// Inputs with fewer products than this are always multiplied out.
const AUTO_MIN_PRODUCTS: usize = 1 << 20;

/// Chooses between the output-sensitive and the classical method. Returns `true` for the former.
pub(crate) fn choose_sparse(
    pf: &[u64],
    pg: &[u64],
    threshold: f64,
    opts: &Options,
    stats: &mut Stats,
) -> bool {
    let products = pf.len() * pg.len();
    if products < AUTO_MIN_PRODUCTS {
        stats.estimated_terms = f64::NAN;
        return false;
    }
    let t0 = Instant::now();
    let (terms, _) = estimate_terms(pf, pg, 16, opts.seed, opts.threads);
    stats.t_estimate += t0.elapsed().as_secs_f64();
    stats.estimated_terms = terms;
    products as f64 / terms >= threshold
}

/// Product over the default field by whichever method is expected to be faster: the
/// output-sensitive one ([`mul_sparse`]) when many products collide, the classical one otherwise.
/// The number of terms of the product is estimated by multiplying out a few slices.
pub fn mul_auto(
    f: &SparsePoly,
    g: &SparsePoly,
    opts: &Options,
) -> Result<(SparsePoly, Stats), Error> {
    crate::par::with_threads(opts.threads, || mul_auto_impl(f, g, opts))
}

fn mul_auto_impl(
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
    let pf: Vec<u64> = f.exps.chunks_exact(nvars).map(|e| layout.pack(e)).collect();
    let pg: Vec<u64> = g.exps.chunks_exact(nvars).map(|e| layout.pack(e)).collect();
    if choose_sparse(&pf, &pg, opts.threshold, opts, &mut stats) {
        let (h, mut st) = mul_sparse(f, g, opts)?;
        st.t_estimate = stats.t_estimate;
        st.estimated_terms = stats.estimated_terms;
        st.method = "sparse";
        return Ok((h, st));
    }
    let t0 = Instant::now();
    let threads = opts.threads.max(1);
    let (packed, coeffs) = mul_classical(&NttRing, &pf, &f.coeffs, &pg, &g.coeffs, threads);
    let t1 = Instant::now();
    let exps = unpack_exponents(&layout, &packed, threads);
    stats.t_unpack += t1.elapsed().as_secs_f64();
    stats.t_classical += t0.elapsed().as_secs_f64();
    stats.method = "classical";
    Ok((
        SparsePoly {
            nvars,
            exps,
            coeffs,
        },
        stats,
    ))
}

/// [`mul_auto`] for coefficients modulo an arbitrary `p` (see [`mul_sparse_mod`]).
pub fn mul_auto_mod(
    f: &SparsePoly,
    g: &SparsePoly,
    p: u64,
    opts: &Options,
) -> Result<(SparsePoly, Stats), Error> {
    crate::par::with_threads(opts.threads, || mul_auto_mod_impl(f, g, p, opts))
}

fn mul_auto_mod_impl(
    f: &SparsePoly,
    g: &SparsePoly,
    p: u64,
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
    let pf: Vec<u64> = f.exps.chunks_exact(nvars).map(|e| layout.pack(e)).collect();
    let pg: Vec<u64> = g.exps.chunks_exact(nvars).map(|e| layout.pack(e)).collect();
    // The output-sensitive method costs more with extra primes (measured: about 1.4 and 1.8
    // times), so the break-even collision ratio is higher.
    let bits = 2.0 * ((p - 1).max(1) as f64).log2() + (f.len().min(g.len()) as f64).log2() + 0.01;
    let factor = if bits < 123.9 { 1.4 } else { 1.8 };
    if bits < 185.9 && choose_sparse(&pf, &pg, opts.threshold * factor, opts, &mut stats) {
        let (h, mut st) = mul_sparse_mod(f, g, p, opts)?;
        st.t_estimate = stats.t_estimate;
        st.estimated_terms = stats.estimated_terms;
        st.method = "sparse";
        return Ok((h, st));
    }
    let t0 = Instant::now();
    let threads = opts.threads.max(1);
    let ring = ModRing::new(p);
    let (packed, coeffs) = mul_classical(&ring, &pf, &f.coeffs, &pg, &g.coeffs, threads);
    let t1 = Instant::now();
    let exps = unpack_exponents(&layout, &packed, threads);
    stats.t_unpack += t1.elapsed().as_secs_f64();
    stats.t_classical += t0.elapsed().as_secs_f64();
    stats.method = "classical";
    Ok((
        SparsePoly {
            nvars,
            exps,
            coeffs,
        },
        stats,
    ))
}

/// Chinese remaindering (Garner's mixed radix form) followed by reduction modulo `p`: for every
/// term, the integer below the product of the primes with the given residues, modulo `p`.
fn crt_reduce<const E: usize>(c1: &[u64], extra: [&[u64]; E], p: u64, threads: usize) -> Vec<u64> {
    let (q1, q2, q3) = (Q, P2::Q, P3::Q);
    let inv_q1_mod_q2 = P2::inv(q1 % q2);
    let inv_q1q2_mod_q3 = P3::inv(P3::mul(q1 % q3, q2 % q3));
    let q1_mod_p = (q1 % p) as u128;
    let q1q2_mod_p = (q1 as u128 * q2 as u128) % p as u128;
    let pp = p as u128;
    let mut out = vec![0u64; c1.len()];
    let chunk = c1.len().div_ceil(threads.max(1)).max(1);
    crate::par::scope(|scope| {
        for (t, dst) in out.chunks_mut(chunk).enumerate() {
            scope.spawn(move || {
                let lo = t * chunk;
                for (i, slot) in dst.iter_mut().enumerate() {
                    let d1 = c1[lo + i];
                    // x = d1 + q1 d2 + q1 q2 d3 with mixed radix digits d2 < q2, d3 < q3.
                    let d2 = if E >= 1 {
                        P2::mul(P2::sub(extra[0][lo + i], d1 % q2), inv_q1_mod_q2)
                    } else {
                        0
                    };
                    let d3 = if E >= 2 {
                        let partial = P3::add(d1 % q3, P3::mul(q1 % q3, d2 % q3));
                        P3::mul(P3::sub(extra[1][lo + i], partial), inv_q1q2_mod_q3)
                    } else {
                        0
                    };
                    let mut x = d1 as u128 % pp;
                    x = (x + q1_mod_p * (d2 as u128 % pp)) % pp;
                    x = (x + (q1q2_mod_p * (d3 as u128 % pp)) % pp) % pp;
                    *slot = x as u64;
                }
            });
        }
    });
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::poly::{
        add_constant, add_constant_mod, mul_naive, mul_naive_mod, power_of_linear,
        power_of_linear_mod, random_poly, random_poly_mod,
    };

    #[test]
    fn layout_is_additive_and_ordered() {
        let mut rng = SplitMix(11);
        for degs in [
            vec![4u32; 16],
            vec![3, 0, 70000, 5, 5, 5, 1],
            vec![1 << 20, 1 << 20],
            vec![2000, 2047, 2048, 1],
        ] {
            let nvars = degs.len();
            let top = SparsePoly::from_terms(nvars, vec![(degs.clone(), 1)]);
            let layout = Layout::new(&top, &top).unwrap();
            let r: Vec<u64> = (0..nvars).map(|_| rng.next()).collect();
            let tables = layout.hash_tables(&r);
            let draw = |rng: &mut SplitMix| -> Vec<u32> {
                degs.iter()
                    .map(|&d| (rng.next() % (d as u64 + 1)) as u32)
                    .collect()
            };
            for _ in 0..200 {
                let (a, b) = (draw(&mut rng), draw(&mut rng));
                let sum: Vec<u32> = a.iter().zip(&b).map(|(x, y)| x + y).collect();
                let (pa, pb, ps) = (layout.pack(&a), layout.pack(&b), layout.pack(&sum));
                assert_eq!(pa + pb, ps);
                assert_eq!(a.cmp(&b), pa.cmp(&pb));
                let mut back = vec![0u32; nvars];
                layout.unpack(ps, &mut back);
                assert_eq!(back, sum);
                let direct = sum
                    .iter()
                    .zip(&r)
                    .fold(0u64, |h, (e, r)| h.wrapping_add(r.wrapping_mul(*e as u64)));
                assert_eq!(layout.hash(ps, &tables, u64::MAX), direct);
                assert_eq!(layout.hash_checked(ps, &tables, u64::MAX), Some(direct));
            }
        }
    }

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

    #[test]
    fn arbitrary_modulus() {
        // 31-bit prime (two NTT primes), 61-bit Mersenne prime and a 64-bit prime (three), and a
        // composite modulus.
        for p in [
            2147483647u64,
            (1 << 61) - 1,
            18446744073709551557,
            1_000_000_007 * 4,
        ] {
            let mut rng = SplitMix(p);
            for (nvars, deg, terms) in [(3, 30, 200), (6, 8, 300), (16, 9, 150)] {
                let f = random_poly_mod(nvars, deg, terms, &mut rng, p);
                let g = random_poly_mod(nvars, deg, terms, &mut rng, p);
                for threads in [1, 3] {
                    let opts = Options {
                        threads,
                        ..Options::default()
                    };
                    let (h, _) = mul_sparse_mod(&f, &g, p, &opts).unwrap();
                    assert_eq!(h, mul_naive_mod(&f, &g, p), "p = {p}");
                }
            }
        }
        // Structured coefficients and many collisions.
        let p = (1 << 61) - 1;
        let f = power_of_linear_mod(4, 6, p);
        let g = add_constant_mod(&f, 1, p);
        let (h, _) = mul_sparse_mod(&f, &g, p, &Options::default()).unwrap();
        assert_eq!(h, mul_naive_mod(&f, &g, p));
        // The automatic choice agrees with both methods.
        for threshold in [0.0, f64::INFINITY] {
            let opts = Options {
                threshold,
                ..Options::default()
            };
            let (a, st) = mul_auto_mod(&f, &g, p, &opts).unwrap();
            assert_eq!(a, h);
            assert_eq!(st.method, "classical"); // too few products to bother estimating
        }
        let q = power_of_linear(5, 9);
        let (reference, _) = mul_sparse(&q, &q, &Options::default()).unwrap();
        for (threshold, method) in [(0.0, "sparse"), (f64::INFINITY, "classical")] {
            let opts = Options {
                threshold,
                threads: 2,
                ..Options::default()
            };
            let (a, st) = mul_auto(&q, &q, &opts).unwrap();
            assert_eq!(a, reference);
            assert_eq!(st.method, method);
        }
        // Coefficients that vanish modulo p: (x + 1)(x + p - 1) = x^2 + p x + (p - 1).
        let p = 97;
        let f = SparsePoly::from_terms_mod(1, vec![(vec![1], 1), (vec![0], 1)], p);
        let g = SparsePoly::from_terms_mod(1, vec![(vec![1], 1), (vec![0], p - 1)], p);
        let (h, _) = mul_sparse_mod(&f, &g, p, &Options::default()).unwrap();
        assert_eq!(h, mul_naive_mod(&f, &g, p));
        assert_eq!(h.len(), 2);
    }
}
