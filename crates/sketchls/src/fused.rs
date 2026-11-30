//! LSQR with one pass over `A` per iteration.
//!
//! LSQR needs `u_{k+1} ∝ Ā v_k − α_k u_k` and then `Āᵀ u_{k+1}`. With `t = R^{-1} v_k` and
//! `z = A t − α_k u_k`, a single row-blocked sweep computes `z` and `Aᵀ z` together (each row
//! block of `A` is read once and reused from cache). Then `β = ‖z‖`, `u_{k+1} = z / β` and
//! `Āᵀ u_{k+1} = R^{-T} (Aᵀ z) / β`. This halves the memory traffic of the two `gemv` calls.
use crate::lapack::trsv_upper;
use crate::lsqr::LsqrResult;

/// Rows per block (override with `FUSED_BR`). Larger blocks amortise TLB misses: a row block of
/// a column-major matrix touches one page per column.
fn block_rows() -> usize {
    std::env::var("FUSED_BR")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(1024)
}

#[inline]
fn dot(a: &[f64], b: &[f64]) -> f64 {
    let mut acc = [0.0f64; 8];
    let (ca, ra) = a.as_chunks::<8>();
    let (cb, rb) = b.as_chunks::<8>();
    for (x, y) in ca.iter().zip(cb) {
        for k in 0..8 {
            acc[k] += x[k] * y[k];
        }
    }
    let mut s = acc.iter().sum::<f64>();
    for (x, y) in ra.iter().zip(rb) {
        s += x * y;
    }
    s
}

/// One sweep: `u ← A t − alpha u` (in place) and returns `(Aᵀ u_new, ‖u_new‖²)`.
fn sweep(
    a: &[f64],
    n: usize,
    d: usize,
    t: &[f64],
    alpha: f64,
    u: &mut [f64],
    threads: usize,
) -> (Vec<f64>, f64) {
    let br = block_rows();
    let rows_per = n.div_ceil(threads).div_ceil(br) * br;
    let parts: Vec<(Vec<f64>, f64)> = std::thread::scope(|sc| {
        let hs: Vec<_> = u
            .chunks_mut(rows_per)
            .enumerate()
            .map(|(p, u_p)| {
                sc.spawn(move || {
                    let r_base = p * rows_per;
                    let mut w = vec![0.0; d];
                    let mut nrm = 0.0;
                    let mut y = vec![0.0f64; br];
                    for (blk, u_b) in u_p.chunks_mut(br).enumerate() {
                        let r0 = r_base + blk * br;
                        let len = u_b.len();
                        let y = &mut y[..len];
                        for (yi, ui) in y.iter_mut().zip(u_b.iter()) {
                            *yi = -alpha * ui;
                        }
                        for j in 0..d {
                            let col = &a[j * n + r0..j * n + r0 + len];
                            let tj = t[j];
                            for (yi, ci) in y.iter_mut().zip(col) {
                                *yi += ci * tj;
                            }
                        }
                        nrm += dot(y, y);
                        for j in 0..d {
                            w[j] += dot(&a[j * n + r0..j * n + r0 + len], y);
                        }
                        u_b.copy_from_slice(y);
                    }
                    (w, nrm)
                })
            })
            .collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let mut w = vec![0.0; d];
    let mut nrm = 0.0;
    for (wp, np) in parts {
        w.iter_mut().zip(&wp).for_each(|(x, y)| *x += y);
        nrm += np;
    }
    (w, nrm)
}

/// `Aᵀ x` by the same blocked, threaded scheme (used once, for the start vector).
fn at_mul(a: &[f64], n: usize, d: usize, x: &[f64], threads: usize) -> Vec<f64> {
    let mut u = x.to_vec();
    let zero = vec![0.0; d];
    // With t = 0 and alpha = -1 the sweep leaves u = x and returns Aᵀ x.
    sweep(a, n, d, &zero, -1.0, &mut u, threads).0
}

fn norm(x: &[f64]) -> f64 {
    x.iter().map(|v| v * v).sum::<f64>().sqrt()
}

/// Same contract as `lsqr::lsqr`.
#[allow(clippy::too_many_arguments)]
pub fn lsqr_fused(
    a: &[f64],
    n: usize,
    d: usize,
    r: &[f64],
    ld: usize,
    rhs: &[f64],
    atol: f64,
    max_iter: usize,
    threads: usize,
) -> LsqrResult {
    let mut u = rhs.to_vec();
    let beta0 = norm(&u);
    u.iter_mut().for_each(|x| *x /= beta0);
    let mut v = at_mul(a, n, d, &u, threads);
    trsv_upper(true, d, r, ld, &mut v);
    let mut alpha = norm(&v);
    v.iter_mut().for_each(|x| *x /= alpha);
    let mut w = v.clone();
    let mut y = vec![0.0; d];
    let (mut phibar, mut rhobar) = (beta0, alpha);
    let mut anorm2 = 0.0;
    let mut iters = 0;
    while iters < max_iter {
        iters += 1;
        let mut t = v.clone();
        trsv_upper(false, d, r, ld, &mut t);
        let (mut atz, nrm2) = sweep(a, n, d, &t, alpha, &mut u, threads);
        let beta = nrm2.sqrt();
        u.iter_mut().for_each(|x| *x /= beta);
        trsv_upper(true, d, r, ld, &mut atz);
        for i in 0..d {
            v[i] = atz[i] / beta - beta * v[i];
        }
        alpha = norm(&v);
        v.iter_mut().for_each(|x| *x /= alpha);
        anorm2 += alpha * alpha + beta * beta;
        let rho = rhobar.hypot(beta);
        let (c, s) = (rhobar / rho, beta / rho);
        let theta = s * alpha;
        rhobar = -c * alpha;
        let phi = c * phibar;
        phibar *= s;
        for i in 0..d {
            y[i] += (phi / rho) * w[i];
            w[i] = v[i] - (theta / rho) * w[i];
        }
        if phibar * alpha * c.abs() <= atol * anorm2.sqrt() * phibar {
            break;
        }
    }
    trsv_upper(false, d, r, ld, &mut y);
    LsqrResult { x: y, iters }
}
