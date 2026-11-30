//! SparseStack sketch: `s` independent blocks of `b` rows; in each block every input row picks
//! one bucket and one sign, with value `±1/√s` (the law of the Lean-verified theorem).

/// SplitMix64 finaliser, used as a keyed hash for (seed, block, row).
#[inline]
pub fn mix64(mut z: u64) -> u64 {
    z = z.wrapping_add(0x9E37_79B9_7F4A_7C15);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

#[inline]
fn bucket_sign(seed: u64, k: usize, i: usize, b: usize) -> (u32, bool) {
    let h = mix64(seed ^ ((k as u64) << 40) ^ i as u64);
    let bucket = (((h >> 32) * b as u64) >> 32) as u32;
    (bucket, h & 1 == 1)
}

const CHUNK: usize = 2048;

/// `S A` for the column-major `n x d` matrix `a`; returns the column-major `(s b) x d` result.
/// Columns are split across threads; rows are processed in chunks so that `A` is read once.
pub fn apply(
    a: &[f64],
    n: usize,
    d: usize,
    s: usize,
    b: usize,
    seed: u64,
    threads: usize,
) -> Vec<f64> {
    let m = s * b;
    let mut out = vec![0.0; m * d];
    let scale = 1.0 / (s as f64).sqrt();
    let threads = threads.max(1).min(d);
    let cols_per = d.div_ceil(threads);
    std::thread::scope(|sc| {
        for (t, out_t) in out.chunks_mut(cols_per * m).enumerate() {
            let j0 = t * cols_per;
            sc.spawn(move || {
                let ncols = out_t.len() / m;
                let mut idx = vec![0u32; s * CHUNK];
                let mut val = vec![0.0f64; s * CHUNK];
                for i0 in (0..n).step_by(CHUNK) {
                    let len = CHUNK.min(n - i0);
                    for k in 0..s {
                        for r in 0..len {
                            let (bk, neg) = bucket_sign(seed, k, i0 + r, b);
                            idx[k * CHUNK + r] = (k * b) as u32 + bk;
                            val[k * CHUNK + r] = if neg { -scale } else { scale };
                        }
                    }
                    for jj in 0..ncols {
                        let col = &a[(j0 + jj) * n + i0..(j0 + jj) * n + i0 + len];
                        let o = &mut out_t[jj * m..(jj + 1) * m];
                        for k in 0..s {
                            let ik = &idx[k * CHUNK..k * CHUNK + len];
                            let vk = &val[k * CHUNK..k * CHUNK + len];
                            for r in 0..len {
                                o[ik[r] as usize] += vk[r] * col[r];
                            }
                        }
                    }
                }
            });
        }
    });
    out
}
