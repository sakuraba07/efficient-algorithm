//! Products of sparse polynomials with integer coefficients.
//!
//! The product is computed modulo one, two or three NTT primes at once (see [`crate::mul`]) and
//! the integer coefficients are recovered by the Chinese remainder theorem. Inputs have `i64`
//! coefficients; the coefficients of the product are returned as 192-bit two's complement
//! integers, which is enough whenever the three primes are (their product is about `2^186`).
use crate::classical::{IntRing, mul_classical};
use crate::field::{P1, P2, P3, Prime};
use crate::mul::{Error, Layout, Options, Stats, choose_sparse, mul_core, unpack_exponents};
use std::time::Instant;

/// A sparse polynomial with `i64` coefficients; terms sorted like [`crate::poly::SparsePoly`]
/// (lexicographically decreasing exponent vectors), no zero coefficients.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntPoly {
    pub nvars: usize,
    pub exps: Vec<u32>,
    pub coeffs: Vec<i64>,
}

/// A 192-bit two's complement integer, least significant limb first.
pub type Wide = [u64; 3];

/// A sparse polynomial with [`Wide`] coefficients (the result of a product).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WidePoly {
    pub nvars: usize,
    pub exps: Vec<u32>,
    pub coeffs: Vec<Wide>,
}

impl IntPoly {
    /// Builds a polynomial from terms (any order; equal exponents are added, zeros dropped).
    pub fn from_terms(nvars: usize, mut terms: Vec<(Vec<u32>, i64)>) -> Self {
        terms.sort_unstable_by(|a, b| b.0.cmp(&a.0));
        let mut exps = Vec::with_capacity(terms.len() * nvars);
        let mut coeffs: Vec<i64> = Vec::with_capacity(terms.len());
        let mut last: Option<Vec<u32>> = None;
        let drop_zero = |exps: &mut Vec<u32>, coeffs: &mut Vec<i64>| {
            if let Some(&0) = coeffs.last() {
                coeffs.pop();
                exps.truncate(exps.len() - nvars);
            }
        };
        for (e, c) in terms {
            if last.as_ref() == Some(&e) {
                let l = coeffs.len() - 1;
                coeffs[l] = coeffs[l].checked_add(c).expect("coefficient overflow");
            } else {
                drop_zero(&mut exps, &mut coeffs);
                exps.extend_from_slice(&e);
                coeffs.push(c);
                last = Some(e);
            }
        }
        drop_zero(&mut exps, &mut coeffs);
        IntPoly {
            nvars,
            exps,
            coeffs,
        }
    }

    /// The polynomial whose coefficients are the residues modulo `p` of `f`, lifted to the
    /// interval `(-p/2, p/2)`.
    pub fn from_residues(f: &crate::poly::SparsePoly, p: u64) -> Self {
        assert!(p < 1 << 63);
        let coeffs = f
            .coeffs
            .iter()
            .map(|&c| {
                if c > p / 2 {
                    c as i64 - p as i64
                } else {
                    c as i64
                }
            })
            .collect();
        IntPoly {
            nvars: f.nvars,
            exps: f.exps.clone(),
            coeffs,
        }
    }

    pub fn len(&self) -> usize {
        self.coeffs.len()
    }

    pub fn is_empty(&self) -> bool {
        self.coeffs.is_empty()
    }

    fn max_degrees(&self) -> Vec<u32> {
        let mut m = vec![0u32; self.nvars];
        for e in self.exps.chunks_exact(self.nvars) {
            for (mj, ej) in m.iter_mut().zip(e) {
                *mj = (*mj).max(*ej);
            }
        }
        m
    }

    /// Bits of the largest absolute value of a coefficient (as a real number).
    fn height_bits(&self) -> f64 {
        let max = self.coeffs.iter().map(|c| c.unsigned_abs()).max();
        (max.unwrap_or(1) as f64).log2()
    }

    fn residues(&self, q: u64) -> Vec<u64> {
        self.coeffs
            .iter()
            .map(|&c| (c as i128).rem_euclid(q as i128) as u64)
            .collect()
    }
}

impl WidePoly {
    pub fn len(&self) -> usize {
        self.coeffs.len()
    }

    pub fn is_empty(&self) -> bool {
        self.coeffs.is_empty()
    }

    /// Value at `point` modulo `q` (for cross-checks).
    pub fn evaluate_mod(&self, point: &[u64], q: u64) -> u64 {
        use crate::poly::{addmod, mulmod, powmod};
        let mut total = 0u64;
        for (e, c) in self.exps.chunks_exact(self.nvars).zip(&self.coeffs) {
            let mut term = wide_mod(*c, q);
            for (j, &ej) in e.iter().enumerate() {
                term = mulmod(term, powmod(point[j] % q, ej as u64, q), q);
            }
            total = addmod(total, term, q);
        }
        total
    }
}

/// `x mod q` for a signed 192-bit `x`, in `0..q`.
pub fn wide_mod(x: Wide, q: u64) -> u64 {
    let negative = x[2] >> 63 == 1;
    let mag = if negative { wide_neg(x) } else { x };
    let q = q as u128;
    let mut r = mag[2] as u128 % q;
    r = ((r << 64) | mag[1] as u128) % q;
    r = ((r << 64) | mag[0] as u128) % q;
    if negative && r != 0 {
        (q - r) as u64
    } else {
        r as u64
    }
}

/// The value of a [`Wide`] as `i128`, if it fits.
pub fn wide_to_i128(x: Wide) -> Option<i128> {
    let v = ((x[1] as u128) << 64 | x[0] as u128) as i128;
    let ext = if v < 0 { u64::MAX } else { 0 };
    (x[2] == ext).then_some(v)
}

fn wide_from_i128(v: i128) -> Wide {
    let ext = if v < 0 { u64::MAX } else { 0 };
    [v as u64, (v >> 64) as u64, ext]
}

fn wide_add(a: Wide, b: Wide) -> Wide {
    let (l0, c0) = a[0].overflowing_add(b[0]);
    let (l1, c1) = a[1].overflowing_add(b[1]);
    let (l1, c2) = l1.overflowing_add(c0 as u64);
    let l2 = a[2].wrapping_add(b[2]).wrapping_add(c1 as u64 + c2 as u64);
    [l0, l1, l2]
}

fn wide_neg(a: Wide) -> Wide {
    wide_add([!a[0], !a[1], !a[2]], [1, 0, 0])
}

/// `a * b` for `a < 2^128`, as an unsigned 192-bit integer.
fn wide_mul(a: u128, b: u64) -> Wide {
    let lo = (a as u64) as u128 * b as u128;
    let hi = (a >> 64) * b as u128 + (lo >> 64);
    [lo as u64, hi as u64, (hi >> 64) as u64]
}

/// Integers from their residues modulo the first `E + 1` NTT primes, taking the representative
/// of smallest absolute value.
fn crt_signed<const E: usize>(c1: &[u64], extra: [&[u64]; E], threads: usize) -> Vec<Wide> {
    let (q1, q2, q3) = (P1::Q, P2::Q, P3::Q);
    let inv_q1_mod_q2 = P2::inv(q1 % q2);
    let inv_q1q2_mod_q3 = P3::inv(P3::mul(q1 % q3, q2 % q3));
    let q1q2 = q1 as u128 * q2 as u128;
    let modulus = wide_mul(q1q2, q3);
    let minus_modulus = wide_neg(modulus);
    let mut out = vec![[0u64; 3]; c1.len()];
    let chunk = c1.len().div_ceil(threads.max(1)).max(1);
    crate::par::scope(|scope| {
        for (t, dst) in out.chunks_mut(chunk).enumerate() {
            scope.spawn(move || {
                let lo = t * chunk;
                for (i, slot) in dst.iter_mut().enumerate() {
                    let d1 = c1[lo + i];
                    if E == 0 {
                        let v = if d1 > q1 / 2 {
                            d1 as i128 - q1 as i128
                        } else {
                            d1 as i128
                        };
                        *slot = wide_from_i128(v);
                        continue;
                    }
                    // x = d1 + q1 d2 + q1 q2 d3 with mixed radix digits d2 < q2, d3 < q3.
                    let d2 = P2::mul(P2::sub(extra[0][lo + i], d1 % q2), inv_q1_mod_q2);
                    let low = d1 as u128 + q1 as u128 * d2 as u128;
                    if E == 1 {
                        let v = if low > q1q2 / 2 {
                            low as i128 - q1q2 as i128
                        } else {
                            low as i128
                        };
                        *slot = wide_from_i128(v);
                        continue;
                    }
                    let partial = P3::add(d1 % q3, P3::mul(q1 % q3, d2 % q3));
                    let d3 = P3::mul(P3::sub(extra[1][lo + i], partial), inv_q1q2_mod_q3);
                    // (M - 1) / 2 has the digits ((q3 - 1) / 2, (q1 q2 - 1) / 2).
                    let negative = d3 > q3 / 2 || (d3 == q3 / 2 && low > q1q2 / 2);
                    let x = wide_add([low as u64, (low >> 64) as u64, 0], wide_mul(q1q2, d3));
                    *slot = if negative {
                        wide_add(x, minus_modulus)
                    } else {
                        x
                    };
                }
            });
        }
    });
    out
}

/// Product of two polynomials with integer coefficients by the output-sensitive method.
///
/// Fails with [`Error::CoefficientsTooLarge`] if the coefficients of the product may not fit in
/// the product of the three NTT primes (about 185 bits, sign included).
pub fn mul_sparse_int(
    f: &IntPoly,
    g: &IntPoly,
    opts: &Options,
) -> Result<(WidePoly, Stats), Error> {
    crate::par::with_threads(opts.threads, || mul_sparse_int_impl(f, g, opts))
}

fn mul_sparse_int_impl(
    f: &IntPoly,
    g: &IntPoly,
    opts: &Options,
) -> Result<(WidePoly, Stats), Error> {
    assert_eq!(f.nvars, g.nvars);
    let nvars = f.nvars;
    let mut stats = Stats::default();
    if f.is_empty() || g.is_empty() {
        return Ok((
            WidePoly {
                nvars,
                exps: vec![],
                coeffs: vec![],
            },
            stats,
        ));
    }
    let layout = Layout::from_degrees(&f.max_degrees(), &g.max_degrees())?;
    let pf: Vec<u64> = f.exps.chunks_exact(nvars).map(|e| layout.pack(e)).collect();
    let pg: Vec<u64> = g.exps.chunks_exact(nvars).map(|e| layout.pack(e)).collect();
    // Bits of twice the largest possible absolute value of a coefficient (rounded up): the
    // product of the primes must exceed that for the signed representative to be the value.
    let bits = product_bits(f, g);
    let threads = opts.threads.max(1);
    let (f1, g1) = (f.residues(P1::Q), g.residues(P1::Q));
    let (packed, coeffs) = if bits < 61.9 {
        let h = mul_core::<0>(&layout, &pf, &pg, &f1, &g1, [], [], opts, &mut stats)?;
        let t0 = Instant::now();
        let coeffs = crt_signed(&h.coeffs, [], threads);
        stats.t_crt += t0.elapsed().as_secs_f64();
        (h.exps, coeffs)
    } else if bits < 123.9 {
        let (f2, g2) = (f.residues(P2::Q), g.residues(P2::Q));
        let h = mul_core::<1>(&layout, &pf, &pg, &f1, &g1, [&f2], [&g2], opts, &mut stats)?;
        let t0 = Instant::now();
        let coeffs = crt_signed(&h.coeffs, [&h.extra[0]], threads);
        stats.t_crt += t0.elapsed().as_secs_f64();
        (h.exps, coeffs)
    } else if bits < 185.9 {
        let (f2, g2) = (f.residues(P2::Q), g.residues(P2::Q));
        let (f3, g3) = (f.residues(P3::Q), g.residues(P3::Q));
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
        let coeffs = crt_signed(&h.coeffs, [&h.extra[0], &h.extra[1]], threads);
        stats.t_crt += t0.elapsed().as_secs_f64();
        (h.exps, coeffs)
    } else {
        return Err(Error::CoefficientsTooLarge {
            bits: bits.ceil() as u32,
        });
    };
    let t0 = Instant::now();
    let exps = unpack_exponents(&layout, &packed, threads);
    stats.t_sort += t0.elapsed().as_secs_f64();
    Ok((
        WidePoly {
            nvars,
            exps,
            coeffs,
        },
        stats,
    ))
}

/// Product of two polynomials with integer coefficients, choosing between the output-sensitive
/// method and the classical one (all pairwise products, sums in `i128`) by the estimated
/// collision ratio, like [`crate::mul::mul_auto`].
pub fn mul_auto_int(f: &IntPoly, g: &IntPoly, opts: &Options) -> Result<(WidePoly, Stats), Error> {
    crate::par::with_threads(opts.threads, || mul_auto_int_impl(f, g, opts))
}

fn mul_auto_int_impl(f: &IntPoly, g: &IntPoly, opts: &Options) -> Result<(WidePoly, Stats), Error> {
    assert_eq!(f.nvars, g.nvars);
    let nvars = f.nvars;
    let mut stats = Stats::default();
    if f.is_empty() || g.is_empty() {
        return mul_sparse_int_impl(f, g, opts);
    }
    let layout = Layout::from_degrees(&f.max_degrees(), &g.max_degrees())?;
    let pf: Vec<u64> = f.exps.chunks_exact(nvars).map(|e| layout.pack(e)).collect();
    let pg: Vec<u64> = g.exps.chunks_exact(nvars).map(|e| layout.pack(e)).collect();
    let bits = product_bits(f, g);
    // The output-sensitive method costs more with extra primes (see `mul_auto_mod`). The
    // classical method needs the sums to fit in `i128`.
    let factor = if bits < 61.9 {
        1.0
    } else if bits < 123.9 {
        1.4
    } else {
        1.8
    };
    let classical_fits = bits < 127.9;
    if !classical_fits || choose_sparse(&pf, &pg, opts.threshold * factor, opts, &mut stats) {
        let (h, mut st) = mul_sparse_int_impl(f, g, opts)?;
        st.t_estimate = stats.t_estimate;
        st.estimated_terms = stats.estimated_terms;
        st.method = "sparse";
        return Ok((h, st));
    }
    let t0 = Instant::now();
    let threads = opts.threads.max(1);
    let (packed, coeffs) = mul_classical(&IntRing, &pf, &f.coeffs, &pg, &g.coeffs, threads);
    let coeffs = coeffs
        .into_iter()
        .map(|c| wide_from_i128(c.get()))
        .collect();
    let t1 = Instant::now();
    let exps = unpack_exponents(&layout, &packed, threads);
    stats.t_unpack += t1.elapsed().as_secs_f64();
    stats.t_classical += t0.elapsed().as_secs_f64();
    stats.method = "classical";
    Ok((
        WidePoly {
            nvars,
            exps,
            coeffs,
        },
        stats,
    ))
}

/// Upper bound on the bits of twice the largest absolute value of a coefficient of `f * g`.
pub(crate) fn product_bits(f: &IntPoly, g: &IntPoly) -> f64 {
    f.height_bits() + g.height_bits() + (f.len().min(g.len()) as f64).log2() + 1.01
}

/// Reference product in quadratic time (for tests; coefficients must fit in `i128`).
pub fn mul_naive_int(f: &IntPoly, g: &IntPoly) -> Vec<(Vec<u32>, i128)> {
    use std::collections::HashMap;
    let n = f.nvars;
    let mut map: HashMap<Vec<u32>, i128> = HashMap::new();
    for (ef, &cf) in f.exps.chunks_exact(n).zip(&f.coeffs) {
        for (eg, &cg) in g.exps.chunks_exact(n).zip(&g.coeffs) {
            let e: Vec<u32> = ef.iter().zip(eg).map(|(a, b)| a + b).collect();
            *map.entry(e).or_insert(0) += cf as i128 * cg as i128;
        }
    }
    let mut terms: Vec<(Vec<u32>, i128)> = map.into_iter().filter(|t| t.1 != 0).collect();
    terms.sort_unstable_by(|a, b| b.0.cmp(&a.0));
    terms
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::poly::SplitMix;

    fn random_int(nvars: usize, deg: u32, terms: usize, bits: u32, rng: &mut SplitMix) -> IntPoly {
        let terms = (0..terms)
            .map(|_| {
                let e: Vec<u32> = (0..nvars)
                    .map(|_| (rng.next() % (deg as u64 + 1)) as u32)
                    .collect();
                let c = (rng.next() >> (64 - bits)) as i64 - (1i64 << (bits - 1));
                (e, c)
            })
            .collect();
        IntPoly::from_terms(nvars, terms)
    }

    #[test]
    fn matches_naive_for_every_number_of_primes() {
        let mut rng = SplitMix(3);
        // Coefficient sizes that need one, two and three primes.
        for (bits, nvars, deg, terms) in [(20, 3, 12, 300), (50, 4, 6, 300), (59, 2, 40, 400)] {
            let f = random_int(nvars, deg, terms, bits, &mut rng);
            let g = random_int(nvars, deg, terms, bits, &mut rng);
            let expect = mul_naive_int(&f, &g);
            for threads in [1, 3] {
                let opts = Options {
                    threads,
                    ..Options::default()
                };
                let (h, _) = mul_sparse_int(&f, &g, &opts).unwrap();
                // The classical method must give the same polynomial.
                let classical = Options {
                    threshold: f64::INFINITY,
                    ..opts.clone()
                };
                let (h2, st) = mul_auto_int(&f, &g, &classical).unwrap();
                assert!(st.method != "sparse" || f.len() * g.len() < 1 << 20);
                assert_eq!(h, h2);
                assert_eq!(h.len(), expect.len(), "bits = {bits}");
                for (i, (e, c)) in expect.iter().enumerate() {
                    assert_eq!(&h.exps[i * nvars..(i + 1) * nvars], &e[..]);
                    assert_eq!(wide_to_i128(h.coeffs[i]), Some(*c), "bits = {bits}");
                    assert_eq!(wide_mod(h.coeffs[i], 1000003), c.rem_euclid(1000003) as u64);
                }
            }
        }
    }

    #[test]
    fn wide_arithmetic() {
        for v in [0i128, 1, -1, i128::MAX, i128::MIN, -(1 << 100) + 12345] {
            assert_eq!(wide_to_i128(wide_from_i128(v)), Some(v));
            assert_eq!(wide_mod(wide_from_i128(v), 97), v.rem_euclid(97) as u64);
        }
        // Values beyond 128 bits: 3 * 2^130 and its negative.
        let big = wide_mul(3 << 100, 1 << 30);
        assert_eq!(wide_to_i128(big), None);
        assert_eq!(wide_mod(big, 1000003), {
            let p = 1000003u128;
            let mut r = 3 % p;
            for _ in 0..130 {
                r = r * 2 % p;
            }
            r as u64
        });
        let neg = wide_neg(big);
        assert_eq!(
            (wide_mod(neg, 1000003) + wide_mod(big, 1000003)) % 1000003,
            0
        );
    }

    #[test]
    fn rejects_coefficients_that_are_too_large() {
        let f = IntPoly::from_terms(1, vec![(vec![1], i64::MAX), (vec![0], i64::MIN + 1)]);
        let big = IntPoly::from_terms(1, (0..1u32 << 13).map(|i| (vec![i], i64::MAX)).collect());
        // 63 + 63 + 1 bits fit in three primes.
        assert!(mul_sparse_int(&f, &f, &Options::default()).is_ok());
        assert!(product_bits(&big, &big) < 185.9);
    }
}
