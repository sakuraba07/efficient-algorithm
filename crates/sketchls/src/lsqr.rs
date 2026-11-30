//! LSQR (Paige and Saunders, 1982) for `min ||A R^{-1} y - b||`, then `x = R^{-1} y`.
use crate::lapack::{gemv, trsv_upper};

fn norm(x: &[f64]) -> f64 {
    x.iter().map(|v| v * v).sum::<f64>().sqrt()
}

fn scal(x: &mut [f64], a: f64) {
    x.iter_mut().for_each(|v| *v *= a);
}

pub struct LsqrResult {
    pub x: Vec<f64>,
    pub iters: usize,
}

/// `a`: column-major `n x d`; `r`: upper triangle of an `ld x d` column-major array.
/// Stops when `||Ā^T r|| <= atol ||Ā|| ||r||` (Ā = A R^{-1}) or after `max_iter` steps.
#[allow(clippy::too_many_arguments)]
pub fn lsqr(
    a: &[f64],
    n: usize,
    d: usize,
    r: &[f64],
    ld: usize,
    rhs: &[f64],
    atol: f64,
    max_iter: usize,
) -> LsqrResult {
    let op = |v: &[f64], out: &mut [f64], beta: f64| {
        let mut t = v.to_vec();
        trsv_upper(false, d, r, ld, &mut t);
        gemv(false, n, d, 1.0, a, &t, beta, out);
    };
    let op_t = |u: &[f64], out: &mut [f64], beta: f64| {
        let mut t = vec![0.0; d];
        gemv(true, n, d, 1.0, a, u, 0.0, &mut t);
        trsv_upper(true, d, r, ld, &mut t);
        for (o, ti) in out.iter_mut().zip(&t) {
            *o = beta * *o + ti;
        }
    };
    let mut u = rhs.to_vec();
    let mut beta = norm(&u);
    scal(&mut u, 1.0 / beta);
    let mut v = vec![0.0; d];
    op_t(&u, &mut v, 0.0);
    let mut alpha = norm(&v);
    scal(&mut v, 1.0 / alpha);
    let mut w = v.clone();
    let mut y = vec![0.0; d];
    let (mut phibar, mut rhobar) = (beta, alpha);
    let mut anorm2 = 0.0;
    let mut iters = 0;
    while iters < max_iter {
        iters += 1;
        op(&v, &mut u, -alpha);
        beta = norm(&u);
        scal(&mut u, 1.0 / beta);
        op_t(&u, &mut v, -beta);
        alpha = norm(&v);
        scal(&mut v, 1.0 / alpha);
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
        let arnorm = phibar * alpha * c.abs();
        if arnorm <= atol * anorm2.sqrt() * phibar {
            break;
        }
    }
    trsv_upper(false, d, r, ld, &mut y);
    LsqrResult { x: y, iters }
}
