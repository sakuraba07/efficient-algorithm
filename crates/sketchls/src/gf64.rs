//! Arithmetic in GF(2^64) = GF(2)[x] / (x^64 + x^4 + x^3 + x + 1) and the polynomial hash used
//! by the seeded sketch. The modulus is irreducible (`analysis/sketch/gf64_irreducible.py`), so
//! this is a field, as `SparseStackCert.certified_seeded` requires.

/// Carry-less 64 x 64 -> 128-bit product (high, low).
#[inline]
pub fn clmul(a: u64, b: u64) -> (u64, u64) {
    #[cfg(target_arch = "aarch64")]
    {
        if std::arch::is_aarch64_feature_detected!("pmull") {
            // SAFETY: the `pmull` feature was detected at run time.
            return unsafe { clmul_pmull(a, b) };
        }
    }
    clmul_soft(a, b)
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "aes")]
unsafe fn clmul_pmull(a: u64, b: u64) -> (u64, u64) {
    let p: u128 = std::arch::aarch64::vmull_p64(a, b);
    ((p >> 64) as u64, p as u64)
}

pub fn clmul_soft(a: u64, b: u64) -> (u64, u64) {
    let (mut hi, mut lo) = (0u64, 0u64);
    for i in 0..64 {
        if (b >> i) & 1 == 1 {
            lo ^= a << i;
            if i > 0 {
                hi ^= a >> (64 - i);
            }
        }
    }
    (hi, lo)
}

/// Reduce `hi * x^64 + lo` modulo the field polynomial: x^64 = x^4 + x^3 + x + 1.
#[inline]
pub fn reduce(hi: u64, lo: u64) -> u64 {
    // hi * (x^4 + x^3 + x + 1) overflows by at most 4 bits; fold those once more.
    let over = (hi >> 60) ^ (hi >> 61) ^ (hi >> 63);
    let t = hi ^ (hi << 1) ^ (hi << 3) ^ (hi << 4);
    lo ^ t ^ over ^ (over << 1) ^ (over << 3) ^ (over << 4)
}

#[inline]
pub fn mul(a: u64, b: u64) -> u64 {
    let (hi, lo) = clmul(a, b);
    reduce(hi, lo)
}

/// Evaluate `sum_j coeffs[j] x^j` at `x` (Horner's rule).
#[inline]
pub fn poly_eval(coeffs: &[u64], x: u64) -> u64 {
    let mut acc = 0u64;
    for &c in coeffs.iter().rev() {
        acc = mul(acc, x) ^ c;
    }
    acc
}

/// Evaluate the polynomial at `xs[i]` for every `i`, writing `out[i]`. Eight points are carried
/// through Horner's rule together so that the carry-less multiplies overlap.
pub fn poly_eval_many(coeffs: &[u64], xs: &[u64], out: &mut [u64]) {
    assert_eq!(xs.len(), out.len());
    #[cfg(target_arch = "aarch64")]
    {
        if std::arch::is_aarch64_feature_detected!("pmull") {
            // SAFETY: the `pmull` feature was detected at run time.
            unsafe { poly_eval_many_pmull(coeffs, xs, out) };
            return;
        }
    }
    for (o, &x) in out.iter_mut().zip(xs) {
        *o = poly_eval(coeffs, x);
    }
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "aes")]
unsafe fn poly_eval_many_pmull(coeffs: &[u64], xs: &[u64], out: &mut [u64]) {
    use std::arch::aarch64::vmull_p64;
    #[inline(always)]
    fn red(p: u128) -> u64 {
        reduce((p >> 64) as u64, p as u64)
    }
    let (xc, xr) = xs.as_chunks::<8>();
    let (oc, or) = out.as_chunks_mut::<8>();
    for (x8, o8) in xc.iter().zip(oc.iter_mut()) {
        let mut acc = [0u64; 8];
        for &c in coeffs.iter().rev() {
            for l in 0..8 {
                acc[l] = red(vmull_p64(acc[l], x8[l])) ^ c;
            }
        }
        *o8 = acc;
    }
    for (o, &x) in or.iter_mut().zip(xr) {
        let mut acc = 0u64;
        for &c in coeffs.iter().rev() {
            acc = red(vmull_p64(acc, x)) ^ c;
        }
        *o = acc;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pmull_matches_software() {
        let mut z = 1u64;
        for _ in 0..1000 {
            z = crate::sketch::mix64(z);
            let w = crate::sketch::mix64(z ^ 7);
            assert_eq!(clmul(z, w), clmul_soft(z, w));
        }
    }

    #[test]
    fn field_axioms_spot_check() {
        let mut z = 3u64;
        for _ in 0..200 {
            z = crate::sketch::mix64(z);
            let (a, b, c) = (z, crate::sketch::mix64(z ^ 1), crate::sketch::mix64(z ^ 2));
            assert_eq!(mul(a, b), mul(b, a));
            assert_eq!(mul(mul(a, b), c), mul(a, mul(b, c)));
            assert_eq!(mul(a, b ^ c), mul(a, b) ^ mul(a, c));
            assert_eq!(mul(a, 1), a);
            // a^(2^64) = a in GF(2^64).
            let mut t = a;
            for _ in 0..64 {
                t = mul(t, t);
            }
            assert_eq!(t, a);
        }
        // Batched evaluation agrees with Horner.
        let coeffs: Vec<u64> = (0..24).map(|j| crate::sketch::mix64(j + 100)).collect();
        let xs: Vec<u64> = (0..37).map(|j| j * 1_000_003 + 5).collect();
        let mut out = vec![0; xs.len()];
        poly_eval_many(&coeffs, &xs, &mut out);
        for (o, &x) in out.iter().zip(&xs) {
            assert_eq!(*o, poly_eval(&coeffs, x));
        }
        // x * x^63 = x^64 = x^4 + x^3 + x + 1.
        assert_eq!(mul(2, 1 << 63), 0b11011);
    }
}
