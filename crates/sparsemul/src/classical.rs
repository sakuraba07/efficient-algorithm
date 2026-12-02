//! Classical sparse multiplication (all term products), for inputs with few collisions.
//!
//! The products are generated in slices of the output order: with both inputs sorted by packed
//! exponent, the products whose exponent falls in `[a, b)` form one window of `g` per term of `f`,
//! and the windows move monotonically as the slice advances. Each slice is sorted by a radix
//! sort and equal exponents are merged. Slices are independent, so threads take contiguous runs
//! of slices. The same slices, sampled, estimate the number of terms of the product.
use crate::field::{P1, Prime};
use crate::poly::SplitMix;

/// Coefficient arithmetic for the classical product: the second factor is preprocessed once.
pub trait Ring: Sync {
    /// Coefficients of the inputs.
    type In: Copy + Send + Sync;
    /// Products and their sums.
    type Out: Copy + Default + PartialEq + Send + Sync;
    fn prepare(&self, b: Self::In) -> Self::In;
    /// `a * b` for a plain `a` and a prepared `b`.
    fn mul(&self, a: Self::In, b_prepared: Self::In) -> Self::Out;
    fn add(&self, a: Self::Out, b: Self::Out) -> Self::Out;
}

/// The integers: `i64` inputs, sums of products in `i128` (the caller checks that they fit).
pub struct IntRing;

/// An `i128` as two limbs (least significant first). Its alignment is 8 bytes, so a product
/// with its exponent takes 24 bytes instead of 32.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct Int128([u64; 2]);

impl Int128 {
    #[inline(always)]
    pub fn new(v: i128) -> Self {
        Int128([v as u64, (v >> 64) as u64])
    }
    #[inline(always)]
    pub fn get(self) -> i128 {
        ((self.0[1] as u128) << 64 | self.0[0] as u128) as i128
    }
}

impl Ring for IntRing {
    type In = i64;
    type Out = Int128;
    #[inline(always)]
    fn prepare(&self, b: i64) -> i64 {
        b
    }
    #[inline(always)]
    fn mul(&self, a: i64, b: i64) -> Int128 {
        Int128::new(a as i128 * b as i128)
    }
    #[inline(always)]
    fn add(&self, a: Int128, b: Int128) -> Int128 {
        Int128::new(a.get() + b.get())
    }
}

/// The default NTT prime field.
pub struct NttRing;

impl Ring for NttRing {
    type In = u64;
    type Out = u64;
    #[inline(always)]
    fn prepare(&self, b: u64) -> u64 {
        P1::to_mont(b)
    }
    #[inline(always)]
    fn mul(&self, a: u64, b: u64) -> u64 {
        P1::mont(a, b)
    }
    #[inline(always)]
    fn add(&self, a: u64, b: u64) -> u64 {
        P1::add(a, b)
    }
}

/// Integers modulo an arbitrary `p >= 2`: Montgomery arithmetic for odd `p < 2^63`, plain
/// 128-bit remainders otherwise.
pub struct ModRing {
    p: u64,
    /// `-p^{-1} mod 2^64` for the Montgomery case, 0 otherwise.
    neg_inv: u64,
    r2: u64,
}

impl ModRing {
    pub fn new(p: u64) -> Self {
        assert!(p >= 2);
        if p % 2 == 1 && p < 1 << 63 {
            let mut inv: u64 = 1;
            for _ in 0..6 {
                inv = inv.wrapping_mul(2u64.wrapping_sub(p.wrapping_mul(inv)));
            }
            let r = (1u128 << 64) % p as u128;
            ModRing {
                p,
                neg_inv: inv.wrapping_neg(),
                r2: ((r * r) % p as u128) as u64,
            }
        } else {
            ModRing {
                p,
                neg_inv: 0,
                r2: 0,
            }
        }
    }

    #[inline(always)]
    fn mont(&self, a: u64, b: u64) -> u64 {
        let t = a as u128 * b as u128;
        let m = (t as u64).wrapping_mul(self.neg_inv);
        let u = ((t + m as u128 * self.p as u128) >> 64) as u64;
        if u >= self.p { u - self.p } else { u }
    }
}

impl Ring for ModRing {
    type In = u64;
    type Out = u64;
    #[inline(always)]
    fn prepare(&self, b: u64) -> u64 {
        if self.neg_inv != 0 {
            self.mont(b, self.r2)
        } else {
            b
        }
    }
    #[inline(always)]
    fn mul(&self, a: u64, b: u64) -> u64 {
        if self.neg_inv != 0 {
            self.mont(a, b)
        } else {
            ((a as u128 * b as u128) % self.p as u128) as u64
        }
    }
    #[inline(always)]
    fn add(&self, a: u64, b: u64) -> u64 {
        let (s, carry) = a.overflowing_add(b);
        if carry || s >= self.p {
            s.wrapping_sub(self.p)
        } else {
            s
        }
    }
}

/// Inputs sorted by increasing packed exponent; the coefficients of `g` are prepared.
struct Sorted<I> {
    fk: Vec<u64>,
    fc: Vec<I>,
    gk: Vec<u64>,
    gc: Vec<I>,
}

/// Scratch space of one thread.
struct Scratch<O> {
    products: Vec<(u64, O)>,
    buffer: Vec<(u64, O)>,
}

impl<O> Default for Scratch<O> {
    fn default() -> Self {
        Scratch {
            products: Vec::new(),
            buffer: Vec::new(),
        }
    }
}

/// For every term of `f`, the first index `j` with `f[i] + g[j] >= a`.
fn window_starts<I>(s: &Sorted<I>, a: u64) -> Vec<u32> {
    let mut lo = vec![0u32; s.fk.len()];
    let mut j = s.gk.len();
    for (i, &fk) in s.fk.iter().enumerate() {
        while j > 0 && fk + s.gk[j - 1] >= a {
            j -= 1;
        }
        lo[i] = j as u32;
    }
    lo
}

/// Sorts `(key, value)` pairs by key, where all keys are below `2^bits`.
///
/// Two radix passes on the top 22 bits, then the (few) items that share those bits are put in
/// order: short runs by insertion, long runs by a comparison sort.
fn radix_sort<O: Copy + Default>(items: &mut Vec<(u64, O)>, buffer: &mut Vec<(u64, O)>, bits: u32) {
    if items.len() < 64 {
        items.sort_unstable_by_key(|t| t.0);
        return;
    }
    const DIGIT: u32 = 11;
    let base = bits.saturating_sub(2 * DIGIT);
    buffer.clear();
    buffer.resize(items.len(), (0, O::default()));
    for pass in 0..2 {
        let shift = base + pass * DIGIT;
        if shift >= bits {
            break;
        }
        let mut count = [0usize; 1 << DIGIT];
        for t in items.iter() {
            count[((t.0 >> shift) & ((1 << DIGIT) - 1)) as usize] += 1;
        }
        let mut sum = 0;
        for c in count.iter_mut() {
            let n = *c;
            *c = sum;
            sum += n;
        }
        for t in items.iter() {
            let d = ((t.0 >> shift) & ((1 << DIGIT) - 1)) as usize;
            buffer[count[d]] = *t;
            count[d] += 1;
        }
        std::mem::swap(items, buffer);
    }
    if base == 0 {
        return;
    }
    // Runs of equal top bits are contiguous now.
    let mut start = 0;
    while start < items.len() {
        let top = items[start].0 >> base;
        let mut end = start + 1;
        while end < items.len() && items[end].0 >> base == top {
            end += 1;
        }
        let run = &mut items[start..end];
        if run.len() > 24 {
            run.sort_unstable_by_key(|t| t.0);
        } else {
            for i in 1..run.len() {
                let t = run[i];
                let mut j = i;
                while j > 0 && run[j - 1].0 > t.0 {
                    run[j] = run[j - 1];
                    j -= 1;
                }
                run[j] = t;
            }
        }
        start = end;
    }
}

/// Generates the products with exponent in `[a, b)` (advancing the windows `lo`), and appends the
/// merged terms, sorted by increasing exponent, to `keys`/`coeffs` when given. Returns the number
/// of products and of distinct exponents.
#[allow(clippy::too_many_arguments)]
fn process_slice<R: Ring>(
    ring: &R,
    s: &Sorted<R::In>,
    lo: &mut [u32],
    a: u64,
    b: u64,
    scratch: &mut Scratch<R::Out>,
    mut out: Option<(&mut Vec<u64>, &mut Vec<R::Out>)>,
) -> (usize, usize) {
    let ng = s.gk.len();
    scratch.products.clear();
    let mut max_off = 0u64;
    for (i, (&fk, &fc)) in s.fk.iter().zip(&s.fc).enumerate() {
        let mut j = lo[i] as usize;
        while j < ng && fk + s.gk[j] < b {
            let off = fk + s.gk[j] - a;
            max_off = max_off.max(off);
            scratch.products.push((off, ring.mul(fc, s.gc[j])));
            j += 1;
        }
        lo[i] = j as u32;
    }
    let products = scratch.products.len();
    radix_sort(
        &mut scratch.products,
        &mut scratch.buffer,
        64 - max_off.leading_zeros(),
    );
    let mut distinct = 0;
    let items = &scratch.products;
    let mut i = 0;
    while i < items.len() {
        let (off, mut c) = items[i];
        i += 1;
        while i < items.len() && items[i].0 == off {
            c = ring.add(c, items[i].1);
            i += 1;
        }
        distinct += 1;
        if let Some((keys, coeffs)) = out.as_mut()
            && c != R::Out::default()
        {
            keys.push(a + off);
            coeffs.push(c);
        }
    }
    (products, distinct)
}

fn prepare<R: Ring>(ring: &R, pf: &[u64], cf: &[R::In], pg: &[u64], cg: &[R::In]) -> Sorted<R::In> {
    // The outer loop of a slice runs over `f`: make it the shorter polynomial.
    let (pf, cf, pg, cg) = if pf.len() <= pg.len() {
        (pf, cf, pg, cg)
    } else {
        (pg, cg, pf, cf)
    };
    let sorted = |p: &[u64], c: &[R::In], prep: bool| -> (Vec<u64>, Vec<R::In>) {
        let mut idx: Vec<u32> = (0..p.len() as u32).collect();
        if !p.is_sorted() {
            if p.iter().rev().is_sorted() {
                idx.reverse();
            } else {
                idx.sort_unstable_by_key(|&i| p[i as usize]);
            }
        }
        let keys = idx.iter().map(|&i| p[i as usize]).collect();
        let coeffs = idx
            .iter()
            .map(|&i| {
                if prep {
                    ring.prepare(c[i as usize])
                } else {
                    c[i as usize]
                }
            })
            .collect();
        (keys, coeffs)
    };
    let (fk, fc) = sorted(pf, cf, false);
    let (gk, gc) = sorted(pg, cg, true);
    Sorted { fk, fc, gk, gc }
}

/// Slice boundaries (increasing, starting at 0 and ending at `end`) cutting the products into
/// about `slices` parts of similar size, from the quantiles of random products.
fn boundaries<I>(s: &Sorted<I>, slices: usize, end: u64, rng: &mut SplitMix) -> Vec<u64> {
    let mut cuts = vec![0u64];
    if slices > 1 {
        let per = 64;
        let mut sample: Vec<u64> = (0..slices * per)
            .map(|_| {
                let i = (rng.next() % s.fk.len() as u64) as usize;
                let j = (rng.next() % s.gk.len() as u64) as usize;
                s.fk[i] + s.gk[j]
            })
            .collect();
        sample.sort_unstable();
        for k in 1..slices {
            let c = sample[k * per];
            if c > *cuts.last().unwrap() {
                cuts.push(c);
            }
        }
    }
    cuts.push(end);
    cuts
}

/// Products per slice: enough that the per-slice pass over `f` is negligible.
fn slice_size<I>(s: &Sorted<I>) -> usize {
    (16 * s.fk.len()).max(1 << 15)
}

/// Estimates the number of terms of the product by multiplying out a sample of slices.
/// Returns `(estimated terms, products multiplied out)`.
pub fn estimate_terms(
    pf: &[u64],
    pg: &[u64],
    samples: usize,
    seed: u64,
    threads: usize,
) -> (f64, usize) {
    let ring = NttRing;
    let ones_f = vec![1u64; pf.len()];
    let ones_g = vec![1u64; pg.len()];
    let s = prepare(&ring, pf, &ones_f, pg, &ones_g);
    let total = s.fk.len() * s.gk.len();
    let mut rng = SplitMix(seed);
    let end = s.fk.last().unwrap() + s.gk.last().unwrap() + 1;
    let slices = total.div_ceil(slice_size(&s) / 4).max(1);
    let cuts = boundaries(&s, slices, end, &mut rng);
    let count = cuts.len() - 1;
    let picks: Vec<usize> = if count <= samples {
        (0..count).collect()
    } else {
        (0..samples)
            .map(|_| (rng.next() % count as u64) as usize)
            .collect()
    };
    let (s_ref, cuts_ref, ring_ref) = (&s, &cuts, &ring);
    let chunk = picks.len().div_ceil(threads.max(1)).max(1);
    let counts: Vec<(usize, usize)> = crate::par::scope(|scope| {
        let handles: Vec<_> = picks
            .chunks(chunk)
            .map(|part| {
                scope.spawn(move || {
                    let mut scratch = Scratch::default();
                    let (mut products, mut distinct) = (0usize, 0usize);
                    for &k in part {
                        let (a, b) = (cuts_ref[k], cuts_ref[k + 1]);
                        let mut lo = window_starts(s_ref, a);
                        let (p, d) =
                            process_slice(ring_ref, s_ref, &mut lo, a, b, &mut scratch, None);
                        products += p;
                        distinct += d;
                    }
                    (products, distinct)
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let products: usize = counts.iter().map(|c| c.0).sum();
    let distinct: usize = counts.iter().map(|c| c.1).sum();
    if products == 0 {
        return (total as f64, 0);
    }
    (total as f64 * distinct as f64 / products as f64, products)
}

/// Product of two polynomials given by packed exponents and coefficients, by multiplying out all
/// pairs. Returns the exponents (decreasing) and coefficients of the nonzero terms.
pub fn mul_classical<R: Ring>(
    ring: &R,
    pf: &[u64],
    cf: &[R::In],
    pg: &[u64],
    cg: &[R::In],
    threads: usize,
) -> (Vec<u64>, Vec<R::Out>) {
    if pf.is_empty() || pg.is_empty() {
        return (Vec::new(), Vec::new());
    }
    let s = prepare(ring, pf, cf, pg, cg);
    let total = s.fk.len() * s.gk.len();
    let end = s.fk.last().unwrap() + s.gk.last().unwrap() + 1;
    let slices = total.div_ceil(slice_size(&s)).max(1);
    let cuts = boundaries(&s, slices, end, &mut SplitMix(0xC1A5));
    let count = cuts.len() - 1;
    let threads = threads.clamp(1, count);
    let per_thread = count.div_ceil(threads);
    let (s, cuts) = (&s, &cuts);
    let pieces: Vec<(Vec<u64>, Vec<R::Out>)> = crate::par::scope(|scope| {
        let handles: Vec<_> = (0..threads)
            .map(|t| {
                scope.spawn(move || {
                    let first = t * per_thread;
                    let last = ((t + 1) * per_thread).min(count);
                    let (mut keys, mut coeffs) = (Vec::new(), Vec::new());
                    if first >= last {
                        return (keys, coeffs);
                    }
                    let mut lo = window_starts(s, cuts[first]);
                    let mut scratch = Scratch::default();
                    for k in first..last {
                        let out = Some((&mut keys, &mut coeffs));
                        process_slice(ring, s, &mut lo, cuts[k], cuts[k + 1], &mut scratch, out);
                    }
                    (keys, coeffs)
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    // Concatenate in decreasing order of exponent.
    let n: usize = pieces.iter().map(|p| p.0.len()).sum();
    let (mut keys, mut coeffs) = (vec![0u64; n], vec![R::Out::default(); n]);
    crate::par::scope(|scope| {
        let (mut krest, mut crest) = (&mut keys[..], &mut coeffs[..]);
        for (k, c) in pieces.iter().rev() {
            let (kd, kr) = krest.split_at_mut(k.len());
            let (cd, cr) = crest.split_at_mut(c.len());
            krest = kr;
            crest = cr;
            scope.spawn(move || {
                for (d, v) in kd.iter_mut().zip(k.iter().rev()) {
                    *d = *v;
                }
                for (d, v) in cd.iter_mut().zip(c.iter().rev()) {
                    *d = *v;
                }
            });
        }
    });
    (keys, coeffs)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    fn reference(p: u64, pf: &[u64], cf: &[u64], pg: &[u64], cg: &[u64]) -> (Vec<u64>, Vec<u64>) {
        let mut map: BTreeMap<u64, u64> = BTreeMap::new();
        for (a, x) in pf.iter().zip(cf) {
            for (b, y) in pg.iter().zip(cg) {
                let c = ((*x as u128 * *y as u128) % p as u128) as u64;
                let slot = map.entry(a + b).or_insert(0);
                *slot = ((*slot as u128 + c as u128) % p as u128) as u64;
            }
        }
        map.into_iter().rev().filter(|(_, c)| *c != 0).unzip()
    }

    #[test]
    fn matches_reference() {
        let mut rng = SplitMix(3);
        for (nf, ng, key_bits, p) in [
            (300usize, 500usize, 12u32, P1::Q),
            (2000, 1500, 40, P1::Q),
            (700, 900, 16, 97),
            (500, 400, 30, (1 << 61) - 1),
            (300, 300, 20, 18446744073709551557),
            (300, 300, 20, 1 << 32),
            (1, 2000, 25, 1_000_003),
        ] {
            let mut gen_poly = |n: usize| -> (Vec<u64>, Vec<u64>) {
                let mut keys: Vec<u64> = (0..n).map(|_| rng.next() >> (64 - key_bits)).collect();
                keys.sort_unstable();
                keys.dedup();
                keys.reverse();
                let coeffs = keys.iter().map(|_| 1 + rng.next() % (p - 1)).collect();
                (keys, coeffs)
            };
            let (pf, cf) = gen_poly(nf);
            let (pg, cg) = gen_poly(ng);
            let expect = reference(p, &pf, &cf, &pg, &cg);
            for threads in [1, 3] {
                let got = if p == P1::Q {
                    mul_classical(&NttRing, &pf, &cf, &pg, &cg, threads)
                } else {
                    mul_classical(&ModRing::new(p), &pf, &cf, &pg, &cg, threads)
                };
                assert_eq!(got, expect, "p = {p}, threads = {threads}");
            }
            // With every slice sampled, the estimate is the exact number of distinct sums.
            let sums: std::collections::BTreeSet<u64> = pf
                .iter()
                .flat_map(|a| pg.iter().map(move |b| a + b))
                .collect();
            let (est, products) = estimate_terms(&pf, &pg, usize::MAX, 1, 2);
            assert_eq!(products, pf.len() * pg.len());
            assert_eq!(est.round() as usize, sums.len());
        }
    }
}
