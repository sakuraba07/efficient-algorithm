//! Sparse multivariate polynomials over the field modulo [`Q`], and test instance generators.
use crate::field::{Q, add, mont, mul, to_mont};

/// A sparse polynomial: term `i` has coefficient `coeffs[i]` and exponent vector
/// `exps[i * nvars..(i + 1) * nvars]`. Exponent vectors are distinct and coefficients are nonzero.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SparsePoly {
    pub nvars: usize,
    pub exps: Vec<u32>,
    pub coeffs: Vec<u64>,
}

impl SparsePoly {
    pub fn len(&self) -> usize {
        self.coeffs.len()
    }

    pub fn is_empty(&self) -> bool {
        self.coeffs.is_empty()
    }

    pub fn exp(&self, i: usize) -> &[u32] {
        &self.exps[i * self.nvars..(i + 1) * self.nvars]
    }

    /// Largest exponent of each variable.
    pub fn max_degrees(&self) -> Vec<u32> {
        let mut m = vec![0u32; self.nvars];
        for e in self.exps.chunks_exact(self.nvars) {
            for (mj, ej) in m.iter_mut().zip(e) {
                *mj = (*mj).max(*ej);
            }
        }
        m
    }

    /// Builds a polynomial over the default field from arbitrary terms: sorts (lexicographically,
    /// largest first), merges equal exponent vectors and drops zero coefficients.
    pub fn from_terms(nvars: usize, terms: Vec<(Vec<u32>, u64)>) -> Self {
        Self::from_terms_mod(nvars, terms, Q)
    }

    /// [`SparsePoly::from_terms`] with coefficients modulo `p`.
    pub fn from_terms_mod(nvars: usize, mut terms: Vec<(Vec<u32>, u64)>, p: u64) -> Self {
        terms.sort_unstable_by(|a, b| b.0.cmp(&a.0));
        let mut exps = Vec::with_capacity(terms.len() * nvars);
        let mut coeffs: Vec<u64> = Vec::with_capacity(terms.len());
        let mut last: Option<Vec<u32>> = None;
        for (e, c) in terms {
            if last.as_ref() == Some(&e) {
                let l = coeffs.len() - 1;
                coeffs[l] = addmod(coeffs[l], c % p, p);
            } else {
                if let Some(&0) = coeffs.last() {
                    coeffs.pop();
                    exps.truncate(exps.len() - nvars);
                }
                exps.extend_from_slice(&e);
                coeffs.push(c % p);
                last = Some(e);
            }
        }
        if let Some(&0) = coeffs.last() {
            coeffs.pop();
            exps.truncate(exps.len() - nvars);
        }
        SparsePoly {
            nvars,
            exps,
            coeffs,
        }
    }

    /// Value at a point for coefficients modulo an arbitrary `p` (slow; for checks).
    pub fn evaluate_mod(&self, point: &[u64], p: u64) -> u64 {
        let mut total = 0u64;
        for (e, &c) in self.exps.chunks_exact(self.nvars).zip(&self.coeffs) {
            let mut term = c % p;
            for (j, &ej) in e.iter().enumerate() {
                term = mulmod(term, powmod(point[j] % p, ej as u64, p), p);
            }
            total = addmod(total, term, p);
        }
        total
    }

    /// Value at a point (`point.len() == nvars`, entries below `Q`).
    pub fn evaluate(&self, point: &[u64]) -> u64 {
        self.evaluate_par(point, 1)
    }

    /// Same as [`SparsePoly::evaluate`], on up to `threads` threads.
    pub fn evaluate_par(&self, point: &[u64], threads: usize) -> u64 {
        crate::par::with_threads(threads, || {
            self.evaluate_bounded(point, &self.max_degrees(), threads)
        })
    }

    /// Same as [`SparsePoly::evaluate_par`], given an upper bound on the exponent of each variable
    /// (saves the pass that computes the largest exponents).
    pub fn evaluate_bounded(&self, point: &[u64], maxd: &[u32], threads: usize) -> u64 {
        if self.is_empty() {
            return 0;
        }
        let tables: Vec<Vec<u64>> = point
            .iter()
            .zip(maxd)
            .map(|(&x, &d)| {
                // Powers in Montgomery form: one Montgomery product per use.
                let mut t = Vec::with_capacity(d as usize + 1);
                let mut acc = to_mont(1);
                for _ in 0..=d {
                    t.push(acc);
                    acc = mul(acc, x);
                }
                t
            })
            .collect();
        let tables = &tables;
        let nvars = self.nvars;
        let chunk = self.len().div_ceil(threads.max(1));
        let partial: Vec<u64> = crate::par::scope(|scope| {
            let handles: Vec<_> = self
                .exps
                .chunks(chunk * nvars)
                .zip(self.coeffs.chunks(chunk))
                .map(|(exps, coeffs)| {
                    scope.spawn(move || {
                        let mut total = 0u64;
                        for (e, &c) in exps.chunks_exact(nvars).zip(coeffs) {
                            let mut term = c;
                            for (j, &ej) in e.iter().enumerate() {
                                if ej != 0 {
                                    term = mont(term, tables[j][ej as usize]);
                                }
                            }
                            total = add(total, term);
                        }
                        total
                    })
                })
                .collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        partial.into_iter().fold(0, add)
    }
}

/// SplitMix64, shared with `bench/baselines/flint_mpoly_mul.c` so that both generate the same
/// instances.
pub struct SplitMix(pub u64);

impl SplitMix {
    #[allow(clippy::should_implement_trait)]
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
}

/// `a * b mod p` for an arbitrary modulus (slow; used to build and check instances).
pub fn mulmod(a: u64, b: u64, p: u64) -> u64 {
    ((a as u128 * b as u128) % p as u128) as u64
}

/// `a + b mod p` for reduced inputs and an arbitrary modulus.
pub fn addmod(a: u64, b: u64, p: u64) -> u64 {
    ((a as u128 + b as u128) % p as u128) as u64
}

/// `a^e mod p` for an arbitrary modulus.
pub fn powmod(mut a: u64, mut e: u64, p: u64) -> u64 {
    let mut r = 1 % p;
    while e > 0 {
        if e & 1 == 1 {
            r = mulmod(r, a, p);
        }
        a = mulmod(a, a, p);
        e >>= 1;
    }
    r
}

/// `(1 + x_1 + ... + x_v)^k` over the default field.
pub fn power_of_linear(nvars: usize, k: u32) -> SparsePoly {
    power_of_linear_mod(nvars, k, Q)
}

/// `(1 + x_1 + ... + x_v)^k` modulo a prime `p > k`, by enumerating multinomial coefficients.
pub fn power_of_linear_mod(nvars: usize, k: u32, p: u64) -> SparsePoly {
    let mut fact = vec![1u64; k as usize + 1];
    for i in 1..=k as usize {
        fact[i] = mulmod(fact[i - 1], i as u64, p);
    }
    let fact = fact;
    let inv_fact: Vec<u64> = fact.iter().map(|&f| powmod(f, p - 2, p)).collect();
    let mut terms = Vec::new();
    let mut e = vec![0u32; nvars];
    fn rec(
        j: usize,
        left: u32,
        acc: u64,
        e: &mut Vec<u32>,
        inv_fact: &[u64],
        p: u64,
        terms: &mut Vec<(Vec<u32>, u64)>,
    ) {
        if j == e.len() {
            terms.push((e.clone(), mulmod(acc, inv_fact[left as usize], p)));
            return;
        }
        for d in 0..=left {
            e[j] = d;
            rec(
                j + 1,
                left - d,
                mulmod(acc, inv_fact[d as usize], p),
                e,
                inv_fact,
                p,
                terms,
            );
        }
        e[j] = 0;
    }
    rec(0, k, fact[k as usize], &mut e, &inv_fact, p, &mut terms);
    SparsePoly::from_terms_mod(nvars, terms, p)
}

/// Adds a constant to a polynomial over the default field.
pub fn add_constant(f: &SparsePoly, c: u64) -> SparsePoly {
    add_constant_mod(f, c, Q)
}

/// Adds a constant to a polynomial modulo `p`.
pub fn add_constant_mod(f: &SparsePoly, c: u64, p: u64) -> SparsePoly {
    let mut terms: Vec<(Vec<u32>, u64)> = (0..f.len())
        .map(|i| (f.exp(i).to_vec(), f.coeffs[i]))
        .collect();
    terms.push((vec![0; f.nvars], c));
    SparsePoly::from_terms_mod(f.nvars, terms, p)
}

/// Random polynomial over the default field (see [`random_poly_mod`]).
pub fn random_poly(nvars: usize, deg: u32, terms: usize, rng: &mut SplitMix) -> SparsePoly {
    random_poly_mod(nvars, deg, terms, rng, Q)
}

/// Random polynomial modulo `p` with `terms` draws of total degree at most `deg` (same generator
/// as the C baseline; duplicates are merged).
pub fn random_poly_mod(
    nvars: usize,
    deg: u32,
    terms: usize,
    rng: &mut SplitMix,
    p: u64,
) -> SparsePoly {
    let mut out = Vec::with_capacity(terms);
    for _ in 0..terms {
        let mut left = deg as u64;
        let mut e = vec![0u32; nvars];
        for ej in e.iter_mut() {
            let mut x = rng.next() % (left + 1);
            if rng.next() % 2 == 1 {
                x /= 2;
            }
            *ej = x as u32;
            left -= x;
        }
        out.push((e, 1 + rng.next() % (p - 1)));
    }
    SparsePoly::from_terms_mod(nvars, out, p)
}

/// Schoolbook product over the default field (reference implementation for tests).
pub fn mul_naive(f: &SparsePoly, g: &SparsePoly) -> SparsePoly {
    mul_naive_mod(f, g, Q)
}

/// Schoolbook product modulo `p` through a hash map.
pub fn mul_naive_mod(f: &SparsePoly, g: &SparsePoly, p: u64) -> SparsePoly {
    use std::collections::HashMap;
    let mut map: HashMap<Vec<u32>, u64> = HashMap::new();
    for i in 0..f.len() {
        for j in 0..g.len() {
            let e: Vec<u32> = f.exp(i).iter().zip(g.exp(j)).map(|(a, b)| a + b).collect();
            let c = mulmod(f.coeffs[i], g.coeffs[j], p);
            let slot = map.entry(e).or_insert(0);
            *slot = addmod(*slot, c, p);
        }
    }
    SparsePoly::from_terms_mod(f.nvars, map.into_iter().collect(), p)
}

/// `base^k` modulo `p` by repeated schoolbook multiplication (for building test instances).
pub fn power_mod(base: &SparsePoly, k: u32, p: u64) -> SparsePoly {
    let mut acc = SparsePoly::from_terms_mod(base.nvars, vec![(vec![0; base.nvars], 1)], p);
    for _ in 0..k {
        acc = mul_naive_mod(&acc, base, p);
    }
    acc
}

/// The sparse 5-variable benchmark of Monagan and Pearce over the default field.
pub fn pearce(k: u32) -> (SparsePoly, SparsePoly) {
    pearce_mod(k, Q)
}

/// The sparse 5-variable benchmark of Monagan and Pearce modulo `p`:
/// `f = (1 + x + y + 2z^2 + 3t^3 + 5u^5)^k`, `g = (1 + u + t + 2z^2 + 3y^3 + 5x^5)^k`.
pub fn pearce_mod(k: u32, p: u64) -> (SparsePoly, SparsePoly) {
    let f = SparsePoly::from_terms_mod(
        5,
        vec![
            (vec![0, 0, 0, 0, 0], 1),
            (vec![1, 0, 0, 0, 0], 1),
            (vec![0, 1, 0, 0, 0], 1),
            (vec![0, 0, 2, 0, 0], 2),
            (vec![0, 0, 0, 3, 0], 3),
            (vec![0, 0, 0, 0, 5], 5),
        ],
        p,
    );
    let g = SparsePoly::from_terms_mod(
        5,
        vec![
            (vec![0, 0, 0, 0, 0], 1),
            (vec![0, 0, 0, 0, 1], 1),
            (vec![0, 0, 0, 1, 0], 1),
            (vec![0, 0, 2, 0, 0], 2),
            (vec![0, 3, 0, 0, 0], 3),
            (vec![5, 0, 0, 0, 0], 5),
        ],
        p,
    );
    (power_mod(&f, k, p), power_mod(&g, k, p))
}
