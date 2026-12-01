//! Arithmetic modulo NTT primes just below 2^62.
//!
//! The default field (all the free functions of this module) is modulo
//! `Q = (2^18 - 1) * 2^46 + 1`. Two more primes with the same interface are provided for
//! multi-modular computations ([`P2`], [`P3`]); generic code goes through the [`Prime`] trait.

/// A prime field with Montgomery and Shoup arithmetic. All methods are thin wrappers around the
/// functions of the corresponding module ([`p1`], [`p2`], [`p3`]).
pub trait Prime: Send + Sync + 'static {
    const Q: u64;
    const TWO_ADICITY: u32;
    /// `2^64 mod Q`.
    const MONT_R: u64;
    fn mont(a: u64, b: u64) -> u64;
    fn mul(a: u64, b: u64) -> u64;
    fn add(a: u64, b: u64) -> u64;
    fn sub(a: u64, b: u64) -> u64;
    fn pow(a: u64, e: u64) -> u64;
    fn inv(a: u64) -> u64;
    fn to_mont(a: u64) -> u64;
    fn shoup(w: u64) -> u64;
    fn mul_shoup(a: u64, w: u64, w_shoup: u64) -> u64;
    fn root_of_unity(k: u32) -> u64;
    fn batch_inv(xs: &mut [u64]);
}

macro_rules! define_prime {
    ($module:ident, $name:ident, $q:expr, $adicity:expr) => {
        pub mod $module {
            /// The prime modulus (below 2^62).
            pub const Q: u64 = $q;
            /// Largest `k` such that `2^k` divides `Q - 1`: power-of-two NTTs up to length `2^k` exist.
            pub const TWO_ADICITY: u32 = $adicity;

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

            /// Marker type for this field (see [`super::Prime`]).
            pub struct $name;

            impl super::Prime for $name {
                const Q: u64 = Q;
                const TWO_ADICITY: u32 = TWO_ADICITY;
                const MONT_R: u64 = MONT_R;
                #[inline(always)]
                fn mont(a: u64, b: u64) -> u64 {
                    mont(a, b)
                }
                #[inline(always)]
                fn mul(a: u64, b: u64) -> u64 {
                    mul(a, b)
                }
                #[inline(always)]
                fn add(a: u64, b: u64) -> u64 {
                    add(a, b)
                }
                #[inline(always)]
                fn sub(a: u64, b: u64) -> u64 {
                    sub(a, b)
                }
                fn pow(a: u64, e: u64) -> u64 {
                    pow(a, e)
                }
                fn inv(a: u64) -> u64 {
                    inv(a)
                }
                #[inline(always)]
                fn to_mont(a: u64) -> u64 {
                    to_mont(a)
                }
                #[inline(always)]
                fn shoup(w: u64) -> u64 {
                    shoup(w)
                }
                #[inline(always)]
                fn mul_shoup(a: u64, w: u64, w_shoup: u64) -> u64 {
                    mul_shoup(a, w, w_shoup)
                }
                fn root_of_unity(k: u32) -> u64 {
                    root_of_unity(k)
                }
                fn batch_inv(xs: &mut [u64]) {
                    batch_inv(xs)
                }
            }
        }
    };
}

// 0x3fffc00000000001 = (2^18 - 1) * 2^46 + 1
define_prime!(p1, P1, 4_611_615_649_683_210_241, 46);
// 0x3fffca8000000001 (2-adicity 39)
define_prime!(p2, P2, 4_611_627_194_555_301_889, 39);
// 0x3ffff3c000000001 (2-adicity 38)
define_prime!(p3, P3, 4_611_672_549_409_947_649, 38);

pub use p1::*;
pub use p2::P2;
pub use p3::P3;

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

    fn is_prime(n: u64) -> bool {
        // Deterministic Miller-Rabin for 64-bit integers.
        let mulmod = |a: u64, b: u64| ((a as u128 * b as u128) % n as u128) as u64;
        let powmod = |mut a: u64, mut e: u64| {
            let mut r = 1u64;
            while e > 0 {
                if e & 1 == 1 {
                    r = mulmod(r, a);
                }
                a = mulmod(a, a);
                e >>= 1;
            }
            r
        };
        let (mut d, mut s) = (n - 1, 0);
        while d % 2 == 0 {
            d /= 2;
            s += 1;
        }
        'witness: for a in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
            let mut x = powmod(a, d);
            if x == 1 || x == n - 1 {
                continue;
            }
            for _ in 0..s - 1 {
                x = mulmod(x, x);
                if x == n - 1 {
                    continue 'witness;
                }
            }
            return false;
        }
        true
    }

    fn check_prime<P: Prime>() {
        assert!(P::Q < 1 << 62 && is_prime(P::Q));
        assert_eq!((P::Q - 1) % (1 << P::TWO_ADICITY), 0);
        assert_eq!((P::Q - 1) >> P::TWO_ADICITY & 1, 1);
        let a = 1234567890123456789 % P::Q;
        let b = P::Q - 5;
        assert_eq!(P::mul(a, b) as u128, (a as u128 * b as u128) % P::Q as u128);
        assert_eq!(P::mul(a, P::inv(a)), 1);
        assert_eq!(P::mont(a, P::to_mont(b)), P::mul(a, b));
        assert_eq!(P::mul_shoup(a, b, P::shoup(b)) % P::Q, P::mul(a, b));
        let z = P::root_of_unity(20);
        assert_eq!(P::pow(z, 1 << 20), 1);
        assert_ne!(P::pow(z, 1 << 19), 1);
        assert_eq!(P::MONT_R as u128, (1u128 << 64) % P::Q as u128);
    }

    #[test]
    fn all_primes() {
        check_prime::<P1>();
        check_prime::<P2>();
        check_prime::<P3>();
    }
}
