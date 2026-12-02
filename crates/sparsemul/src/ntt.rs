//! Cyclic number-theoretic transform of power-of-two length modulo an NTT prime ([`Prime`]).
//!
//! The forward transform leaves the values in a permuted (evaluation-tree) order and the inverse
//! transform expects that order, so no bit-reversal pass is needed for convolutions. Each block of
//! the evaluation tree uses a single twiddle factor, and the recursion is depth-first so that small
//! blocks stay in cache. Values are kept lazily reduced (Harvey's butterflies).
use crate::field::{P1, Prime};
use std::marker::PhantomData;
use std::mem::MaybeUninit;
use std::sync::atomic::{AtomicUsize, Ordering};

/// Blocks up to this length are transformed layer by layer.
const BASE_LEN: usize = 1 << 12;
/// Blocks up to this length are not split across threads.
const PAR_MIN_LEN: usize = 1 << 15;
/// Above `BASE_LEN`, this many levels are done in one pass over a block.
const TOP_LEVELS: u32 = 4;
/// Words touched at a time by such a pass (all segments together); sized for the L1 cache.
const COLS_WORDS: usize = 1 << 13;

/// Twiddle tables valid for every transform length up to `2^log_max`.
pub struct Tables<P: Prime = P1> {
    field: PhantomData<P>,
    log_max: u32,
    /// `fwd[m + i]` (for `m = 2^d`, `i < m`) is the twiddle of node `i` at depth `d`.
    fwd: Vec<(u64, u64)>,
    inv: Vec<(u64, u64)>,
}

impl<P: Prime> Tables<P> {
    pub fn new(log_max: u32, threads: usize) -> Self {
        // Entry 1 is the root (level 0, twiddle 1); entry 0 is unused.
        let one = (1u64, P::shoup(1));
        let mut tables = Tables {
            field: PhantomData,
            log_max: 1,
            fwd: vec![one; 2],
            inv: vec![one; 2],
        };
        tables.extend_to(log_max, threads);
        tables
    }

    /// Adds the levels needed for transforms of length up to `2^log_max` (existing levels do not
    /// depend on the maximal length and are kept).
    pub fn extend_to(&mut self, log_max: u32, threads: usize) {
        if log_max <= self.log_max {
            return;
        }
        let n = 1usize << log_max;
        self.fwd.reserve_exact(n - self.fwd.len());
        self.inv.reserve_exact(n - self.inv.len());
        // Node (d, i) uses w_{2m}^{bitrev_d(i)} with m = 2^d, where w_{2m} is a primitive 2m-th root.
        for d in self.log_max..log_max {
            let m = 1usize << d;
            debug_assert_eq!(self.fwd.len(), m);
            fill_level::<P>(
                &mut self.fwd.spare_capacity_mut()[..m],
                &mut self.inv.spare_capacity_mut()[..m],
                P::root_of_unity(d + 1),
                d,
                threads,
            );
            // SAFETY: `fill_level` initialized the first `m` spare elements of both vectors.
            unsafe {
                self.fwd.set_len(2 * m);
                self.inv.set_len(2 * m);
            }
        }
        self.log_max = log_max;
    }

    pub fn log_max(&self) -> u32 {
        self.log_max
    }

    /// Forward transform in place. Input below `P::Q` (or `2Q`); output below `4Q`, permuted order.
    pub fn forward(&self, a: &mut [u64]) {
        assert!(a.len().is_power_of_two() && a.len() <= 1 << self.log_max);
        self.fwd_rec(a, 1);
    }

    /// Forward transform using up to `threads` threads.
    pub fn forward_par(&self, a: &mut [u64], threads: usize) {
        assert!(a.len().is_power_of_two() && a.len() <= 1 << self.log_max);
        self.fwd_par_from(a, 0, threads);
    }

    /// Forward transform of a sparse input given as `(position, value)` pairs (positions may
    /// repeat; values below `P::Q`). `dst` must be zero on entry. The top levels of the evaluation
    /// tree are skipped: the term `c x^j` is written directly into every block of a deeper level,
    /// which costs `terms * blocks` products instead of full passes over the array.
    pub fn forward_sparse(&self, dst: &mut [u64], terms: &[(u32, u64)], threads: usize) {
        let n = dst.len();
        assert!(n.is_power_of_two() && n <= 1 << self.log_max);
        let log_n = n.trailing_zeros();
        // Deepest level d with terms * 2^d <= n / 8, keeping blocks of at least BASE_LEN.
        let mut d = 0u32;
        while (n >> (d + 1)) >= BASE_LEN && (terms.len() << (d + 1)) <= n / 8 {
            d += 1;
        }
        // With several threads, go a little deeper if that gives every thread two blocks: writing
        // the terms then costs about as much as the level it replaces, but each block is filled
        // and transformed in one go.
        while threads > 1
            && (1usize << d) < 2 * threads
            && (n >> (d + 1)) > PAR_MIN_LEN
            && (terms.len() << (d + 1)) <= n / 2
        {
            d += 1;
        }
        if d == 0 {
            for &(pos, val) in terms {
                let slot = &mut dst[pos as usize];
                *slot = P::add(*slot, val);
            }
            return self.forward_par(dst, threads);
        }
        let blocks = 1usize << d;
        let block_len = n >> d;
        let log_block = log_n - d;
        // Block i is the input modulo x^block_len - c_i with c_i = w^{bitrev_d(i)}, w a primitive
        // 2^d-th root of unity: x^j becomes c_i^{j / block_len} x^{j mod block_len}.
        let w = P::to_mont(P::root_of_unity(d));
        let mut powers = vec![P::to_mont(1); blocks];
        for k in 1..blocks {
            powers[k] = P::mont(powers[k - 1], w);
        }
        let powers = &powers;
        let base = Shared(dst.as_mut_ptr());
        // With enough blocks per thread, each block is filled and transformed in one go (while
        // it is in cache); the load is then even up to one block per thread.
        let direct = threads <= 1 || blocks >= 2 * threads || block_len <= PAR_MIN_LEN;
        par_tasks(threads, blocks, |i| {
            // SAFETY: task `i` is the only one touching block `i`, and `dst` is borrowed mutably
            // for the whole call.
            let block = unsafe { base.slice(i * block_len, block_len) };
            let e = ((i as u64).reverse_bits() >> (64 - d)) as usize;
            for &(pos, val) in terms {
                let q = (pos as usize) >> log_block;
                let rho = (pos as usize) & (block_len - 1);
                let v = P::mont(val, powers[(e * q) & (blocks - 1)]);
                block[rho] = P::add(block[rho], v);
            }
            if direct {
                self.fwd_rec(block, blocks + i);
            }
        });
        if !direct {
            self.fwd_par_from(dst, d, threads);
        }
    }

    /// Transforms every block of depth `d` (block `i` is node `2^d + i`) with up to `threads`
    /// threads. Blocks are handed out dynamically; if there are too few of them for an even
    /// load, a few more levels are first done in a single pass, in parallel over columns.
    fn fwd_par_from(&self, a: &mut [u64], d: u32, threads: usize) {
        let blocks = 1usize << d;
        let block_len = a.len() >> d;
        if threads <= 1 {
            for (i, block) in a.chunks_exact_mut(block_len).enumerate() {
                self.fwd_rec(block, blocks + i);
            }
            return;
        }
        let base = Shared(a.as_mut_ptr());
        let k = split_levels(blocks, block_len, threads);
        let (sub, sub_len) = (blocks << k, block_len >> k);
        if k > 0 {
            let ranges = column_ranges(sub_len, threads);
            let ranges = &ranges;
            par_tasks(threads, blocks * ranges.len(), |task| {
                let (i, (c0, c1)) = (task / ranges.len(), ranges[task % ranges.len()]);
                // SAFETY: the tasks own disjoint column ranges of disjoint blocks.
                let mut segs: Vec<&mut [u64]> = (0..1usize << k)
                    .map(|s| unsafe { base.slice(i * block_len + s * sub_len + c0, c1 - c0) })
                    .collect();
                self.fwd_cols(&mut segs, blocks + i, k);
            });
        }
        par_tasks(threads, sub, |i| {
            // SAFETY: task `i` is the only one touching block `i`.
            let block = unsafe { base.slice(i * sub_len, sub_len) };
            self.fwd_rec(block, sub + i);
        });
    }

    /// Inverse transform using up to `threads` threads (see [`Tables::inverse`]).
    pub fn inverse_par(&self, a: &mut [u64], extra: u64, threads: usize) {
        let n = a.len();
        assert!(n.is_power_of_two() && n <= 1 << self.log_max);
        let scale = P::mul(P::inv(n as u64 % P::Q), extra);
        let k = split_levels(1, n, threads).max(if n > BASE_LEN { TOP_LEVELS } else { 0 });
        let k = k.min(n.trailing_zeros());
        if k == 0 {
            self.inv_rec(a, 1);
            let scale_shoup = P::shoup(scale);
            for x in a.iter_mut() {
                let v = P::mul_shoup(*x, scale, scale_shoup);
                *x = if v >= P::Q { v - P::Q } else { v };
            }
            return;
        }
        let (sub, sub_len) = (1usize << k, n >> k);
        let base = Shared(a.as_mut_ptr());
        par_tasks(threads, sub, |i| {
            // SAFETY: task `i` is the only one touching block `i`.
            let block = unsafe { base.slice(i * sub_len, sub_len) };
            self.inv_rec(block, sub + i);
        });
        // The top levels and the scaling in a single pass, in parallel over columns.
        let ranges = column_ranges(sub_len, threads);
        let ranges = &ranges;
        par_tasks(threads, ranges.len(), |task| {
            let (c0, c1) = ranges[task];
            // SAFETY: the tasks own disjoint column ranges.
            let mut segs: Vec<&mut [u64]> = (0..sub)
                .map(|s| unsafe { base.slice(s * sub_len + c0, c1 - c0) })
                .collect();
            self.inv_cols(&mut segs, 1, k, Some(scale));
        });
    }

    /// Levels `0..k` below `node` on `2^k` segments of equal length (the same column range of
    /// each child block at depth `k`), a cache-sized group of columns at a time.
    fn fwd_cols(&self, segs: &mut [&mut [u64]], node: usize, k: u32) {
        let cols = segs[0].len();
        let step = (COLS_WORDS >> k).max(8);
        let mut c = 0;
        while c < cols {
            let e = (c + step).min(cols);
            for j in 0..k {
                let s = 1usize << (k - j);
                for (i, group) in segs.chunks_exact_mut(s).enumerate() {
                    let tw = self.fwd[(node << j) + i];
                    let (lo, hi) = group.split_at_mut(s / 2);
                    for (l, h) in lo.iter_mut().zip(hi.iter_mut()) {
                        fwd_pairs::<P>(&mut l[c..e], &mut h[c..e], tw);
                    }
                }
            }
            c = e;
        }
    }

    /// Inverse of [`Tables::fwd_cols`]. With `scale`, the last level also multiplies every value
    /// by it and reduces fully.
    fn inv_cols(&self, segs: &mut [&mut [u64]], node: usize, k: u32, scale: Option<u64>) {
        let cols = segs[0].len();
        let step = (COLS_WORDS >> k).max(8);
        let mut c = 0;
        while c < cols {
            let e = (c + step).min(cols);
            for j in (0..k).rev() {
                let s = 1usize << (k - j);
                for (i, group) in segs.chunks_exact_mut(s).enumerate() {
                    let tw = self.inv[(node << j) + i];
                    let (lo, hi) = group.split_at_mut(s / 2);
                    for (l, h) in lo.iter_mut().zip(hi.iter_mut()) {
                        match scale {
                            Some(sc) if j == 0 => {
                                let wsc = P::mul(tw.0, sc);
                                inv_pairs_scaled::<P>(
                                    &mut l[c..e],
                                    &mut h[c..e],
                                    (sc, P::shoup(sc)),
                                    (wsc, P::shoup(wsc)),
                                );
                            }
                            _ => inv_pairs::<P>(&mut l[c..e], &mut h[c..e], tw),
                        }
                    }
                }
            }
            c = e;
        }
    }

    fn fwd_rec(&self, a: &mut [u64], node: usize) {
        let n = a.len();
        if n <= BASE_LEN {
            let mut len = n;
            let mut first = node;
            while len >= 2 {
                for (b, block) in a.chunks_exact_mut(len).enumerate() {
                    fwd_block::<P>(block, self.fwd[first + b]);
                }
                len /= 2;
                first *= 2;
            }
            return;
        }
        fwd_block::<P>(a, self.fwd[node]);
        let (lo, hi) = a.split_at_mut(n / 2);
        self.fwd_rec(lo, 2 * node);
        self.fwd_rec(hi, 2 * node + 1);
    }

    /// Inverse transform in place, including the division by the length. Input below `2Q` in the
    /// permuted order; output fully reduced in natural order. `extra` is multiplied into every
    /// output (use it to absorb Montgomery factors).
    pub fn inverse(&self, a: &mut [u64], extra: u64) {
        self.inverse_par(a, extra, 1);
    }

    fn inv_rec(&self, a: &mut [u64], node: usize) {
        let n = a.len();
        if n <= BASE_LEN {
            let mut len = 2;
            // Deepest level first: its first node index is node * n / 2.
            let mut first = node * (n / 2);
            while len <= n {
                for (b, block) in a.chunks_exact_mut(len).enumerate() {
                    inv_block::<P>(block, self.inv[first + b]);
                }
                len *= 2;
                first /= 2;
            }
            return;
        }
        let k = TOP_LEVELS.min((n / BASE_LEN).trailing_zeros());
        let sub_len = n >> k;
        for (i, block) in a.chunks_exact_mut(sub_len).enumerate() {
            self.inv_rec(block, (node << k) + i);
        }
        let mut segs: Vec<&mut [u64]> = a.chunks_exact_mut(sub_len).collect();
        self.inv_cols(&mut segs, node, k, None);
    }
}

/// A raw pointer into an array whose disjoint parts are handed to different threads.
#[derive(Clone, Copy)]
struct Shared(*mut u64);
// SAFETY: the users below give every task its own part of the array.
unsafe impl Send for Shared {}
unsafe impl Sync for Shared {}

impl Shared {
    /// # Safety
    /// The range must lie inside the array, the array must be mutably borrowed by the caller for
    /// `'a`, and no other live reference may overlap the range.
    unsafe fn slice<'a>(self, start: usize, len: usize) -> &'a mut [u64] {
        unsafe { std::slice::from_raw_parts_mut(self.0.add(start), len) }
    }
}

/// Runs `task(0), ..., task(count - 1)` on up to `threads` threads, handing tasks out dynamically.
fn par_tasks(threads: usize, count: usize, task: impl Fn(usize) + Sync) {
    let threads = threads.min(count);
    if threads <= 1 {
        for i in 0..count {
            task(i);
        }
        return;
    }
    let next = AtomicUsize::new(0);
    let work = || {
        loop {
            let i = next.fetch_add(1, Ordering::Relaxed);
            if i >= count {
                break;
            }
            task(i);
        }
    };
    let work = &work;
    crate::par::scope(|scope| {
        for _ in 0..threads {
            scope.spawn(work);
        }
    });
}

/// Number of further levels to split `blocks` blocks of length `block_len` so that `threads`
/// threads get an even load (at least four blocks per thread), keeping blocks of a useful size.
fn split_levels(blocks: usize, block_len: usize, threads: usize) -> u32 {
    let mut k = 0;
    if threads > 1 {
        while (blocks << k) < 4 * threads && (block_len >> k) > PAR_MIN_LEN {
            k += 1;
        }
    }
    k
}

/// Splits `0..cols` into about `4 * threads` ranges.
fn column_ranges(cols: usize, threads: usize) -> Vec<(usize, usize)> {
    let step = cols.div_ceil(4 * threads.max(1)).max(64);
    (0..cols)
        .step_by(step)
        .map(|c| (c, (c + step).min(cols)))
        .collect()
}

/// Fills one level of the twiddle tables: entry `i` is `w^{bitrev_d(i)}` (forward) and its
/// inverse, each with its Shoup constant. `w` is a primitive `2m`-th root for `m = fwd.len()`.
/// Every element of `fwd` and `inv_level` is initialized on return.
fn fill_level<P: Prime>(
    fwd: &mut [MaybeUninit<(u64, u64)>],
    inv_level: &mut [MaybeUninit<(u64, u64)>],
    w: u64,
    d: u32,
    threads: usize,
) {
    let m = fwd.len();
    let threads = if m < 1 << 14 { 1 } else { threads.max(1) };
    let chunk = m.div_ceil(threads);
    // Powers of w with their Shoup constants, in natural order.
    let mut pw: Vec<(u64, u64)> = Vec::with_capacity(m);
    let w_mont = P::to_mont(w);
    crate::par::scope(|scope| {
        for (k, part) in pw.spare_capacity_mut()[..m].chunks_mut(chunk).enumerate() {
            scope.spawn(move || {
                let mut acc = P::pow(w, (k * chunk) as u64);
                for x in part.iter_mut() {
                    x.write((acc, P::shoup(acc)));
                    acc = P::mont(acc, w_mont);
                }
            });
        }
    });
    // SAFETY: the threads above wrote all `m` elements.
    unsafe { pw.set_len(m) };
    let pw = &pw;
    crate::par::scope(|scope| {
        for (k, (fpart, ipart)) in fwd
            .chunks_mut(chunk)
            .zip(inv_level.chunks_mut(chunk))
            .enumerate()
        {
            scope.spawn(move || {
                for (off, (f, g)) in fpart.iter_mut().zip(ipart.iter_mut()).enumerate() {
                    let i = (k * chunk + off) as u64;
                    let e = (i.reverse_bits() >> (64 - d)) as usize;
                    f.write(pw[e]);
                    // w^{-e} = -w^{m - e}, and the Shoup constant of P::Q - u is !P::shoup(u).
                    g.write(if e == 0 {
                        pw[0]
                    } else {
                        (P::Q - pw[m - e].0, !pw[m - e].1)
                    });
                }
            });
        }
    });
}

/// `(x, y) -> (x + w y, x - w y)` for `x` in the first half of the block and `y` in the second;
/// inputs below `4Q`, outputs below `4Q`.
#[inline(always)]
fn fwd_block<P: Prime>(block: &mut [u64], tw: (u64, u64)) {
    let (lo, hi) = block.split_at_mut(block.len() / 2);
    fwd_pairs::<P>(lo, hi, tw);
}

#[inline(always)]
fn fwd_pairs<P: Prime>(lo: &mut [u64], hi: &mut [u64], (w, ws): (u64, u64)) {
    if w == 1 {
        for (x, y) in lo.iter_mut().zip(hi.iter_mut()) {
            let u = if *x >= (2 * P::Q) {
                *x - (2 * P::Q)
            } else {
                *x
            };
            let t = if *y >= (2 * P::Q) {
                *y - (2 * P::Q)
            } else {
                *y
            };
            *x = u + t;
            *y = u + (2 * P::Q) - t;
        }
        return;
    }
    for (x, y) in lo.iter_mut().zip(hi.iter_mut()) {
        let u = if *x >= (2 * P::Q) {
            *x - (2 * P::Q)
        } else {
            *x
        };
        let t = P::mul_shoup(*y, w, ws);
        *x = u + t;
        *y = u + (2 * P::Q) - t;
    }
}

/// `(x, y) -> (x + y, (x - y) w)`; inputs below `2Q`, outputs below `2Q`.
#[inline(always)]
fn inv_block<P: Prime>(block: &mut [u64], tw: (u64, u64)) {
    let (lo, hi) = block.split_at_mut(block.len() / 2);
    inv_pairs::<P>(lo, hi, tw);
}

#[inline(always)]
fn inv_pairs<P: Prime>(lo: &mut [u64], hi: &mut [u64], (w, ws): (u64, u64)) {
    for (x, y) in lo.iter_mut().zip(hi.iter_mut()) {
        let u = *x;
        let v = *y;
        let s = u + v;
        *x = if s >= (2 * P::Q) { s - (2 * P::Q) } else { s };
        *y = P::mul_shoup(u + (2 * P::Q) - v, w, ws);
    }
}

/// [`inv_pairs`] followed by a multiplication by a constant and a full reduction; `sc` is the
/// constant and `wsc` its product with the twiddle factor (both with their Shoup constants).
#[inline(always)]
fn inv_pairs_scaled<P: Prime>(lo: &mut [u64], hi: &mut [u64], sc: (u64, u64), wsc: (u64, u64)) {
    for (x, y) in lo.iter_mut().zip(hi.iter_mut()) {
        let u = *x;
        let v = *y;
        let s = P::mul_shoup(u + v, sc.0, sc.1);
        let d = P::mul_shoup(u + (2 * P::Q) - v, wsc.0, wsc.1);
        *x = if s >= P::Q { s - P::Q } else { s };
        *y = if d >= P::Q { d - P::Q } else { d };
    }
}

/// Reduces lazily reduced values (below `4Q`) to below `2Q`.
#[inline(always)]
pub fn reduce_2q_in<P: Prime>(x: u64) -> u64 {
    if x >= 2 * P::Q { x - 2 * P::Q } else { x }
}

/// [`reduce_2q_in`] for the default field.
#[inline(always)]
pub fn reduce_2q(x: u64) -> u64 {
    reduce_2q_in::<P1>(x)
}

/// Reference cyclic convolution in quadratic time (for tests).
pub fn cyclic_convolution_naive(a: &[u64], b: &[u64]) -> Vec<u64> {
    let n = a.len();
    let mut c = vec![0u64; n];
    for (i, &x) in a.iter().enumerate() {
        for (j, &y) in b.iter().enumerate() {
            let k = (i + j) % n;
            c[k] = crate::field::add(c[k], crate::field::mul(x, y));
        }
    }
    c
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::{Q, mont, mul};

    #[test]
    fn convolution_matches_naive() {
        for log_n in [1u32, 2, 5, 10, 13, 17, 19] {
            let n = 1usize << log_n;
            let tables: Tables = Tables::new(log_n.max(3), 2);
            let mut s = 42u64 + log_n as u64;
            let mut rnd = || {
                s = s
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407);
                (s >> 2) % Q
            };
            let a: Vec<u64> = (0..n).map(|_| rnd()).collect();
            let b: Vec<u64> = (0..n).map(|_| rnd()).collect();
            let expect = if n <= 1 << 10 {
                Some(cyclic_convolution_naive(&a, &b))
            } else {
                None
            };
            // Sparse forward transform against the dense one.
            if log_n >= 13 {
                // Few terms: many small blocks. Many terms: a few large blocks, which are split
                // further across the threads.
                let count = if log_n >= 19 { n / 32 } else { 40 };
                let terms: Vec<(u32, u64)> = (0..count)
                    .map(|k| ((rnd() % n as u64) as u32, a[k]))
                    .collect();
                let mut dense = vec![0u64; n];
                for &(pos, val) in &terms {
                    dense[pos as usize] = crate::field::add(dense[pos as usize], val);
                }
                tables.forward(&mut dense);
                let mut sparse = vec![0u64; n];
                tables.forward_sparse(&mut sparse, &terms, 2 + (log_n as usize % 2));
                let same = dense.iter().zip(&sparse).all(|(x, y)| x % Q == y % Q);
                assert!(same, "sparse forward, n = {n}");
            }
            let (mut fa, mut fb) = (a.clone(), b.clone());
            tables.forward(&mut fa);
            tables.forward_par(&mut fb, 3);
            let mut c: Vec<u64> = fa
                .iter()
                .zip(&fb)
                .map(|(x, y)| mont(reduce_2q(*x), reduce_2q(*y)))
                .collect();
            tables.inverse_par(&mut c, crate::field::pow(2, 64), 1 + (log_n as usize % 3));
            if let Some(e) = expect {
                assert_eq!(c, e, "n = {n}");
            } else {
                // Spot-check one coefficient.
                let k = 12345 % n;
                let mut acc = 0u64;
                for (i, &x) in a.iter().enumerate() {
                    acc = crate::field::add(acc, mul(x, b[(k + n - i) % n]));
                }
                assert_eq!(c[k], acc);
            }
        }
    }
}
