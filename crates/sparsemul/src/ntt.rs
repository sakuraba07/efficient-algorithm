//! Cyclic number-theoretic transform of power-of-two length modulo [`Q`].
//!
//! The forward transform leaves the values in a permuted (evaluation-tree) order and the inverse
//! transform expects that order, so no bit-reversal pass is needed for convolutions. Each block of
//! the evaluation tree uses a single twiddle factor, and the recursion is depth-first so that small
//! blocks stay in cache. Values are kept lazily reduced (Harvey's butterflies).
use crate::field::{Q, add, inv, mont, mul, mul_shoup, pow, root_of_unity, shoup, to_mont};

const TWO_Q: u64 = 2 * Q;
/// Blocks up to this length are transformed layer by layer.
const BASE_LEN: usize = 1 << 12;
/// Blocks up to this length are not split across threads.
const PAR_MIN_LEN: usize = 1 << 15;

/// Twiddle tables valid for every transform length up to `2^log_max`.
pub struct Tables {
    log_max: u32,
    /// `fwd[m + i]` (for `m = 2^d`, `i < m`) is the twiddle of node `i` at depth `d`.
    fwd: Vec<(u64, u64)>,
    inv: Vec<(u64, u64)>,
}

impl Tables {
    pub fn new(log_max: u32, threads: usize) -> Self {
        let log_max = log_max.max(1);
        let n = 1usize << log_max;
        let mut fwd = vec![(1u64, shoup(1)); n];
        let mut inv_t = vec![(1u64, shoup(1)); n];
        // Node (d, i) uses w_{2m}^{bitrev_d(i)} with m = 2^d, where w_{2m} is a primitive 2m-th root.
        let mut fwd_rest = &mut fwd[2..];
        let mut inv_rest = &mut inv_t[2..];
        for d in 1..log_max {
            let m = 1usize << d;
            let (fwd_level, fr) = fwd_rest.split_at_mut(m);
            let (inv_level, ir) = inv_rest.split_at_mut(m);
            fwd_rest = fr;
            inv_rest = ir;
            fill_level(fwd_level, inv_level, root_of_unity(d + 1), d, threads);
        }
        Tables {
            log_max,
            fwd,
            inv: inv_t,
        }
    }

    pub fn log_max(&self) -> u32 {
        self.log_max
    }

    /// Forward transform in place. Input below `Q` (or `2Q`); output below `4Q`, permuted order.
    pub fn forward(&self, a: &mut [u64]) {
        assert!(a.len().is_power_of_two() && a.len() <= 1 << self.log_max);
        self.fwd_rec(a, 1);
    }

    /// Forward transform using up to `threads` threads.
    pub fn forward_par(&self, a: &mut [u64], threads: usize) {
        assert!(a.len().is_power_of_two() && a.len() <= 1 << self.log_max);
        self.fwd_par(a, 1, threads);
    }

    /// Forward transform of a sparse input given as `(position, value)` pairs (positions may
    /// repeat; values below `Q`). `dst` must be zero on entry. The top levels of the evaluation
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
        if d == 0 {
            for &(pos, val) in terms {
                let slot = &mut dst[pos as usize];
                *slot = add(*slot, val);
            }
            return self.forward_par(dst, threads);
        }
        let blocks = 1usize << d;
        let block_len = n >> d;
        let log_block = log_n - d;
        // Block i is the input modulo x^block_len - c_i with c_i = w^{bitrev_d(i)}, w a primitive
        // 2^d-th root of unity: x^j becomes c_i^{j / block_len} x^{j mod block_len}.
        let w = to_mont(root_of_unity(d));
        let mut powers = vec![to_mont(1); blocks];
        for k in 1..blocks {
            powers[k] = mont(powers[k - 1], w);
        }
        let powers = &powers;
        let per_thread = blocks.div_ceil(threads.max(1));
        std::thread::scope(|scope| {
            for (t, part) in dst.chunks_mut(per_thread * block_len).enumerate() {
                scope.spawn(move || {
                    for (off, block) in part.chunks_mut(block_len).enumerate() {
                        let i = t * per_thread + off;
                        let e = ((i as u64).reverse_bits() >> (64 - d)) as usize;
                        for &(pos, val) in terms {
                            let q = (pos as usize) >> log_block;
                            let rho = (pos as usize) & (block_len - 1);
                            let v = mont(val, powers[(e * q) & (blocks - 1)]);
                            block[rho] = add(block[rho], v);
                        }
                        self.fwd_rec(block, blocks + i);
                    }
                });
            }
        });
    }

    fn fwd_par(&self, a: &mut [u64], node: usize, threads: usize) {
        let n = a.len();
        if threads <= 1 || n <= PAR_MIN_LEN {
            return self.fwd_rec(a, node);
        }
        fwd_block(a, self.fwd[node]);
        let (lo, hi) = a.split_at_mut(n / 2);
        std::thread::scope(|scope| {
            scope.spawn(|| self.fwd_par(lo, 2 * node, threads / 2));
            self.fwd_par(hi, 2 * node + 1, threads - threads / 2);
        });
    }

    /// Inverse transform using up to `threads` threads (see [`Tables::inverse`]).
    pub fn inverse_par(&self, a: &mut [u64], extra: u64, threads: usize) {
        assert!(a.len().is_power_of_two() && a.len() <= 1 << self.log_max);
        self.inv_par(a, 1, threads);
        let scale = mul(inv(a.len() as u64 % Q), extra);
        let scale_shoup = shoup(scale);
        let chunk = a.len().div_ceil(threads.max(1));
        std::thread::scope(|scope| {
            for part in a.chunks_mut(chunk) {
                scope.spawn(move || {
                    for x in part.iter_mut() {
                        let v = mul_shoup(*x, scale, scale_shoup);
                        *x = if v >= Q { v - Q } else { v };
                    }
                });
            }
        });
    }

    fn inv_par(&self, a: &mut [u64], node: usize, threads: usize) {
        let n = a.len();
        if threads <= 1 || n <= PAR_MIN_LEN {
            return self.inv_rec(a, node);
        }
        let (lo, hi) = a.split_at_mut(n / 2);
        std::thread::scope(|scope| {
            scope.spawn(|| self.inv_par(lo, 2 * node, threads / 2));
            self.inv_par(hi, 2 * node + 1, threads - threads / 2);
        });
        inv_block(a, self.inv[node]);
    }

    fn fwd_rec(&self, a: &mut [u64], node: usize) {
        let n = a.len();
        if n <= BASE_LEN {
            let mut len = n;
            let mut first = node;
            while len >= 2 {
                for (b, block) in a.chunks_exact_mut(len).enumerate() {
                    fwd_block(block, self.fwd[first + b]);
                }
                len /= 2;
                first *= 2;
            }
            return;
        }
        fwd_block(a, self.fwd[node]);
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
                    inv_block(block, self.inv[first + b]);
                }
                len *= 2;
                first /= 2;
            }
            return;
        }
        let (lo, hi) = a.split_at_mut(n / 2);
        self.inv_rec(lo, 2 * node);
        self.inv_rec(hi, 2 * node + 1);
        inv_block(a, self.inv[node]);
    }
}

/// Fills one level of the twiddle tables: entry `i` is `w^{bitrev_d(i)}` (forward) and its
/// inverse, each with its Shoup constant. `w` is a primitive `2m`-th root for `m = level.len()`.
fn fill_level(
    fwd: &mut [(u64, u64)],
    inv_level: &mut [(u64, u64)],
    w: u64,
    d: u32,
    threads: usize,
) {
    let m = fwd.len();
    let threads = if m < 1 << 14 { 1 } else { threads.max(1) };
    let chunk = m.div_ceil(threads);
    // Powers of w with their Shoup constants, in natural order.
    let mut pw = vec![(1u64, 0u64); m];
    let w_mont = to_mont(w);
    std::thread::scope(|scope| {
        for (k, part) in pw.chunks_mut(chunk).enumerate() {
            scope.spawn(move || {
                let mut acc = pow(w, (k * chunk) as u64);
                for x in part.iter_mut() {
                    *x = (acc, shoup(acc));
                    acc = mont(acc, w_mont);
                }
            });
        }
    });
    let pw = &pw;
    std::thread::scope(|scope| {
        for (k, (fpart, ipart)) in fwd
            .chunks_mut(chunk)
            .zip(inv_level.chunks_mut(chunk))
            .enumerate()
        {
            scope.spawn(move || {
                for (off, (f, g)) in fpart.iter_mut().zip(ipart.iter_mut()).enumerate() {
                    let i = (k * chunk + off) as u64;
                    let e = (i.reverse_bits() >> (64 - d)) as usize;
                    *f = pw[e];
                    // w^{-e} = -w^{m - e}, and the Shoup constant of Q - u is !shoup(u).
                    *g = if e == 0 {
                        pw[0]
                    } else {
                        (Q - pw[m - e].0, !pw[m - e].1)
                    };
                }
            });
        }
    });
}

/// `(x, y) -> (x + w y, x - w y)`; inputs below `4Q`, outputs below `4Q`.
#[inline(always)]
fn fwd_block(block: &mut [u64], (w, ws): (u64, u64)) {
    let (lo, hi) = block.split_at_mut(block.len() / 2);
    if w == 1 {
        for (x, y) in lo.iter_mut().zip(hi.iter_mut()) {
            let u = if *x >= TWO_Q { *x - TWO_Q } else { *x };
            let t = if *y >= TWO_Q { *y - TWO_Q } else { *y };
            *x = u + t;
            *y = u + TWO_Q - t;
        }
        return;
    }
    for (x, y) in lo.iter_mut().zip(hi.iter_mut()) {
        let u = if *x >= TWO_Q { *x - TWO_Q } else { *x };
        let t = mul_shoup(*y, w, ws);
        *x = u + t;
        *y = u + TWO_Q - t;
    }
}

/// `(x, y) -> (x + y, (x - y) w)`; inputs below `2Q`, outputs below `2Q`.
#[inline(always)]
fn inv_block(block: &mut [u64], (w, ws): (u64, u64)) {
    let (lo, hi) = block.split_at_mut(block.len() / 2);
    for (x, y) in lo.iter_mut().zip(hi.iter_mut()) {
        let u = *x;
        let v = *y;
        let s = u + v;
        *x = if s >= TWO_Q { s - TWO_Q } else { s };
        *y = mul_shoup(u + TWO_Q - v, w, ws);
    }
}

/// Reduces lazily reduced values (below `4Q`) to below `2Q`.
#[inline(always)]
pub fn reduce_2q(x: u64) -> u64 {
    if x >= TWO_Q { x - TWO_Q } else { x }
}

/// Reference cyclic convolution in quadratic time (for tests).
pub fn cyclic_convolution_naive(a: &[u64], b: &[u64]) -> Vec<u64> {
    let n = a.len();
    let mut c = vec![0u64; n];
    for (i, &x) in a.iter().enumerate() {
        for (j, &y) in b.iter().enumerate() {
            let k = (i + j) % n;
            c[k] = crate::field::add(c[k], mul(x, y));
        }
    }
    c
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::mont;

    #[test]
    fn convolution_matches_naive() {
        for log_n in [1u32, 2, 5, 10, 13, 17] {
            let n = 1usize << log_n;
            let tables = Tables::new(log_n.max(3), 2);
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
                let terms: Vec<(u32, u64)> =
                    (0..40).map(|k| ((rnd() % n as u64) as u32, a[k])).collect();
                let mut dense = vec![0u64; n];
                for &(pos, val) in &terms {
                    dense[pos as usize] = crate::field::add(dense[pos as usize], val);
                }
                tables.forward(&mut dense);
                let mut sparse = vec![0u64; n];
                tables.forward_sparse(&mut sparse, &terms, 2);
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
