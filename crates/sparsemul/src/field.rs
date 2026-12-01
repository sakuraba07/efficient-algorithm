//! Arithmetic modulo the NTT prime `Q = (2^20 - 1) * 2^42 + 1` (just below 2^62).

/// The prime modulus. `Q - 1` is divisible by `2^42`, so power-of-two NTTs up to that length exist.
pub const Q: u64 = 4_611_615_649_683_210_241;
/// Largest `k` such that `2^k` divides `Q - 1`.
pub const TWO_ADICITY: u32 = 42;

/// `-Q^{-1} mod 2^64`.
const Q_NEG_INV: u64 = {
    // Newton iteration for the inverse of an odd number modulo 2^64.
    let mut inv: u64 = 1;
    let mut i = 0;
    while i < 6 {
        inv = inv.wrapping_mul(2u64.wrapping_sub(Q.wrapping_mul(inv)));
        i += 1;
    }
    inv.wrapping_neg()
};
/// `2^128 mod Q`.
const R2: u64 = {
    let r = (1u128 << 64) % Q as u128;
    ((r * r) % Q as u128) as u64
};

/// Montgomery product `a * b / 2^64 mod Q`. Accepts inputs below `2Q`; the result is below `Q`.
#[inline(always)]
pub fn mont(a: u64, b: u64) -> u64 {
    let t = a as u128 * b as u128;
    let m = (t as u64).wrapping_mul(Q_NEG_INV);
    let u = ((t + m as u128 * Q as u128) >> 64) as u64;
    if u >= Q { u - Q } else { u }
}

/// `a * b mod Q` for inputs below `2Q`.
#[inline(always)]
pub fn mul(a: u64, b: u64) -> u64 {
    mont(mont(a, b), R2)
}

/// `a + b mod Q` for reduced inputs.
#[inline(always)]
pub fn add(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= Q { s - Q } else { s }
}

/// `a - b mod Q` for reduced inputs.
#[inline(always)]
pub fn sub(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { a + Q - b }
}

/// `a^e mod Q`.
pub fn pow(mut a: u64, mut e: u64) -> u64 {
    let mut r = 1;
    while e > 0 {
        if e & 1 == 1 {
            r = mul(r, a);
        }
        a = mul(a, a);
        e >>= 1;
    }
    r
}

/// `a^{-1} mod Q` (for `a != 0`).
pub fn inv(a: u64) -> u64 {
    pow(a, Q - 2)
}

/// Replaces every element by its inverse (all must be nonzero), with a single field inversion.
pub fn batch_inv(xs: &mut [u64]) {
    if xs.is_empty() {
        return;
    }
    let mut prefix = Vec::with_capacity(xs.len());
    let mut acc = 1u64;
    for &x in xs.iter() {
        prefix.push(acc);
        acc = mul(acc, x);
    }
    let mut inv_acc = inv(acc);
    for i in (0..xs.len()).rev() {
        let x = xs[i];
        xs[i] = mul(inv_acc, prefix[i]);
        inv_acc = mul(inv_acc, x);
    }
}

/// `2^64 mod Q`: multiplying by it (with [`mul`]) converts to Montgomery form.
pub const MONT_R: u64 = ((1u128 << 64) % Q as u128) as u64;

/// Converts `a` to Montgomery form `a * 2^64 mod Q`, so that `mont(x, to_mont(a)) = x * a`.
#[inline(always)]
pub fn to_mont(a: u64) -> u64 {
    mont(a, R2)
}

/// Replaces every element `x` (nonzero, below `Q`) by `x^{-1} * 2^64 mod Q`, so that
/// `mont(y, result) = y / x`. Three Montgomery products per element and one field inversion.
pub fn batch_inv_mont(xs: &mut [u64], scratch: &mut Vec<u64>) {
    if xs.is_empty() {
        return;
    }
    // prefix[i] = x_0 ... x_{i-1} / 2^(64 i)
    scratch.clear();
    let mut acc = 1u64;
    for &x in xs.iter() {
        scratch.push(acc);
        acc = mont(acc, x);
    }
    // Invariant: inv_acc = (x_0 ... x_i / 2^(64 (i + 1)))^{-1} * 2^64.
    let mut inv_acc = mul(inv(acc), MONT_R);
    for i in (0..xs.len()).rev() {
        let x = xs[i];
        xs[i] = mont(scratch[i], inv_acc);
        inv_acc = mont(inv_acc, x);
    }
}

/// Shoup constant `floor(w * 2^64 / Q)` for a fixed multiplier `w < Q`.
#[inline]
pub fn shoup(w: u64) -> u64 {
    (((w as u128) << 64) / Q as u128) as u64
}

/// `a * w mod Q` up to one extra `Q`: the result is below `2Q` for any `a`.
#[inline(always)]
pub fn mul_shoup(a: u64, w: u64, w_shoup: u64) -> u64 {
    let hi = ((a as u128 * w_shoup as u128) >> 64) as u64;
    a.wrapping_mul(w).wrapping_sub(hi.wrapping_mul(Q))
}

/// A primitive `2^k`-th root of unity.
pub fn root_of_unity(k: u32) -> u64 {
    assert!(k <= TWO_ADICITY);
    let mut x = 2u64;
    // A quadratic non-residue generates the full 2-power subgroup.
    while pow(x, (Q - 1) / 2) == 1 {
        x += 1;
    }
    let g = pow(x, (Q - 1) >> TWO_ADICITY);
    pow(g, 1u64 << (TWO_ADICITY - k))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn field_ops() {
        let a = 1234567890123456789 % Q;
        let b = Q - 5;
        assert_eq!(mul(a, b) as u128, (a as u128 * b as u128) % Q as u128);
        assert_eq!(mul(a, inv(a)), 1);
        let w = 987654321987654321 % Q;
        let r = mul_shoup(a, w, shoup(w));
        assert_eq!(r % Q, mul(a, w));
        let mut v = vec![3, a, b, 77];
        let orig = v.clone();
        batch_inv(&mut v);
        for (x, y) in v.iter().zip(&orig) {
            assert_eq!(mul(*x, *y), 1);
        }
        let mut v = vec![3, a, b, 77, 1];
        let orig = v.clone();
        batch_inv_mont(&mut v, &mut Vec::new());
        for (x, y) in v.iter().zip(&orig) {
            assert_eq!(mont(*y, *x), 1);
            assert_eq!(mont(a, *x), mul(a, inv(*y)));
        }
        assert_eq!(mont(a, to_mont(b)), mul(a, b));
        assert_eq!(to_mont(1), MONT_R);
        let z = root_of_unity(10);
        assert_eq!(pow(z, 1 << 10), 1);
        assert_ne!(pow(z, 1 << 9), 1);
    }
}
