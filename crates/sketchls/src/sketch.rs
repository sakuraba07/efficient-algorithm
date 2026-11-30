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

/// `S A` for the column-major `n x d` matrix `a`, with buckets and signs from `splitmix64`
/// (fast, but not covered by the Lean certificate: it is not a k-wise independent family).
pub fn apply(
    a: &[f64],
    n: usize,
    d: usize,
    s: usize,
    b: usize,
    seed: u64,
    threads: usize,
) -> Vec<f64> {
    let table = build_table(n, s, threads, |k, i0, out| {
        for (r, o) in out.iter_mut().enumerate() {
            let (bk, neg) = bucket_sign(seed, k, i0 + r, b);
            *o = bk | (u32::from(neg) << 31);
        }
    });
    scatter(a, n, d, s, b, threads, &table)
}

/// `S A` with buckets and signs from the seeded polynomial hash of
/// `SparseStackCert.certified_seeded`: the polynomial with coefficients `coeffs` (degree
/// `< coeffs.len()`, which must be `4q` for the moment order `q` of the certificate) over
/// GF(2^64) is evaluated at the site `k n + i`; the low `log2 b` bits of the value give the
/// bucket and the next bit the sign. `b` must be a power of two, so that this split of the 64
/// bits is a bijection `F ≃ (bucket, sign) × R`.
pub fn apply_seeded(
    a: &[f64],
    n: usize,
    d: usize,
    s: usize,
    b: usize,
    coeffs: &[u64],
    threads: usize,
) -> Vec<f64> {
    assert!(
        b.is_power_of_two() && b < (1 << 31),
        "b must be a power of two below 2^31"
    );
    let lb = b.trailing_zeros();
    let table = build_table(n, s, threads, |k, i0, out| {
        let xs: Vec<u64> = (0..out.len()).map(|r| (k * n + i0 + r) as u64).collect();
        let mut vs = vec![0u64; out.len()];
        crate::gf64::poly_eval_many(coeffs, &xs, &mut vs);
        for (o, v) in out.iter_mut().zip(vs) {
            *o = (v & (b as u64 - 1)) as u32 | ((((v >> lb) & 1) as u32) << 31);
        }
    });
    scatter(a, n, d, s, b, threads, &table)
}

/// The table `t[k n + i] = bucket | sign << 31` for every (block, row) site, filled in
/// parallel: `fill(k, i0, out)` writes the entries of block `k` for rows `i0..i0 + out.len()`.
fn build_table<Fl>(n: usize, s: usize, threads: usize, fill: Fl) -> Vec<u32>
where
    Fl: Fn(usize, usize, &mut [u32]) + Sync,
{
    let mut table = vec![0u32; s * n];
    let per = (s * n).div_ceil(threads.max(1)).max(1);
    let fill = &fill;
    std::thread::scope(|sc| {
        for (t, part) in table.chunks_mut(per).enumerate() {
            sc.spawn(move || {
                let start = t * per;
                let mut pos = 0;
                while pos < part.len() {
                    let site = start + pos;
                    let (k, i0) = (site / n, site % n);
                    let len = (n - i0).min(part.len() - pos).min(CHUNK);
                    fill(k, i0, &mut part[pos..pos + len]);
                    pos += len;
                }
            });
        }
    });
    table
}

/// Columns are split across threads; rows are processed in chunks so that `A` is read once.
fn scatter(
    a: &[f64],
    n: usize,
    d: usize,
    s: usize,
    b: usize,
    threads: usize,
    table: &[u32],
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
                for i0 in (0..n).step_by(CHUNK) {
                    let len = CHUNK.min(n - i0);
                    for jj in 0..ncols {
                        let col = &a[(j0 + jj) * n + i0..(j0 + jj) * n + i0 + len];
                        let o = &mut out_t[jj * m..(jj + 1) * m];
                        for k in 0..s {
                            let tk = &table[k * n + i0..k * n + i0 + len];
                            let base = k * b;
                            for r in 0..len {
                                let e = tk[r];
                                let v = if e >> 31 == 1 { -scale } else { scale };
                                o[base + (e & 0x7fff_ffff) as usize] += v * col[r];
                            }
                        }
                    }
                }
            });
        }
    });
    out
}
