//! Benchmark: LAPACK `dgels` versus sketch-and-precondition LSQR with given (s, b) sketches.
//!
//! Usage: bench N D KIND S:B[:Q] [S:B[:Q] ...]
//!   With `:Q` the sketch uses the seeded GF(2^64) polynomial hash of degree < 4Q covered by
//!   `SparseStackCert.certified_seeded` (seed from /dev/urandom) and the one-pass LSQR.
//!   KIND = gauss (i.i.d. Gaussian) or coherent (Gaussian with 1% of rows scaled by 1e3 and
//!   column scales spanning 1e-4..1), or illcond (G M with G Gaussian and M = diag(σ) Qᵀ for a random
//!   orthogonal Q and σ spanning 1..1e-8, so κ(A) ≈ 1e8).
use sketchls::{fused, lapack, lsqr, sketch};
use std::time::Instant;

fn gaussians(n: usize, seed: u64) -> Vec<f64> {
    let mut out = Vec::with_capacity(n + 1);
    let mut i = 0u64;
    while out.len() < n {
        let h1 = sketch::mix64(seed ^ (2 * i));
        let h2 = sketch::mix64(seed ^ (2 * i + 1));
        let u1 = ((h1 >> 11) as f64 + 0.5) / (1u64 << 53) as f64;
        let u2 = (h2 >> 11) as f64 / (1u64 << 53) as f64;
        let r = (-2.0 * u1.ln()).sqrt();
        let t = 2.0 * std::f64::consts::PI * u2;
        out.push(r * t.cos());
        out.push(r * t.sin());
        i += 1;
    }
    out.truncate(n);
    out
}

/// `k` uniformly random field elements (the polynomial coefficients) from the OS.
fn urandom_seed(k: usize) -> Vec<u64> {
    use std::io::Read;
    let mut buf = vec![0u8; 8 * k];
    std::fs::File::open("/dev/urandom")
        .and_then(|mut f| f.read_exact(&mut buf))
        .expect("cannot read /dev/urandom");
    buf.as_chunks::<8>()
        .0
        .iter()
        .map(|c| u64::from_le_bytes(*c))
        .collect()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let n: usize = args[1].parse().unwrap();
    let d: usize = args[2].parse().unwrap();
    let kind = args[3].as_str();
    let configs: Vec<(usize, usize, Option<usize>)> = args[4..]
        .iter()
        .map(|c| {
            let f: Vec<usize> = c.split(':').map(|x| x.parse().unwrap()).collect();
            (f[0], f[1], f.get(2).copied())
        })
        .collect();
    let threads = std::thread::available_parallelism()
        .map(|x| x.get())
        .unwrap_or(1);

    let mut a = gaussians(n * d, 1);
    if kind == "coherent" {
        for j in 0..d {
            let cs = 10f64.powf(-4.0 * j as f64 / (d - 1) as f64);
            for i in 0..n {
                let rs = if sketch::mix64(77 ^ i as u64).is_multiple_of(100) {
                    1e3
                } else {
                    1.0
                };
                a[j * n + i] *= cs * rs;
            }
        }
    }
    if kind == "illcond" {
        // Q: orthonormal columns (modified Gram-Schmidt, column-major d x d).
        let mut q = gaussians(d * d, 5);
        for j in 0..d {
            for i in 0..j {
                let dp: f64 = (0..d).map(|r| q[i * d + r] * q[j * d + r]).sum();
                for r in 0..d {
                    q[j * d + r] -= dp * q[i * d + r];
                }
            }
            let nr = (0..d).map(|r| q[j * d + r].powi(2)).sum::<f64>().sqrt();
            q[j * d..(j + 1) * d].iter_mut().for_each(|v| *v /= nr);
        }
        // M = diag(σ) Qᵀ, so A = G M has singular values ≈ √n σ and mixed columns
        // (a pure column scaling G diag(σ) would be harmless for the normal equations).
        let mut m = vec![0.0; d * d];
        for c in 0..d {
            for r in 0..d {
                let sr = 10f64.powf(-8.0 * r as f64 / (d - 1) as f64);
                m[c * d + r] = sr * q[r * d + c];
            }
        }
        a = lapack::gemm(n, d, d, &a, &m);
    }
    let xt = gaussians(d, 2);
    let mut rhs = vec![0.0; n];
    lapack::gemv(false, n, d, 1.0, &a, &xt, 0.0, &mut rhs);
    let noise = gaussians(n, 3);
    let bn = rhs.iter().map(|v| v * v).sum::<f64>().sqrt() / (n as f64).sqrt();
    rhs.iter_mut()
        .zip(&noise)
        .for_each(|(r, e)| *r += 1e-3 * bn * e);

    let resid = |x: &[f64]| {
        let mut r = rhs.clone();
        lapack::gemv(false, n, d, -1.0, &a, x, 1.0, &mut r);
        r.iter().map(|v| v * v).sum::<f64>().sqrt()
    };

    let reps: usize = std::env::var("REPS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(3);
    // Warm up BLAS threads.
    {
        let mut w = gaussians(200 * 50, 9);
        lapack::geqrf(200, 50, &mut w);
    }
    // Baseline: dgels on a copy (minimum over `reps` runs).
    let mut t_gels = f64::INFINITY;
    let mut x_ref = Vec::new();
    for _ in 0..reps {
        let mut ac = a.clone();
        let mut bc = rhs.clone();
        let t0 = Instant::now();
        lapack::gels(n, d, &mut ac, &mut bc);
        t_gels = t_gels.min(t0.elapsed().as_secs_f64());
        x_ref = bc[..d].to_vec();
    }
    let r_ref = resid(&x_ref);
    let errs = |x: &[f64]| {
        let dx = x
            .iter()
            .zip(&x_ref)
            .map(|(p, q)| (p - q).powi(2))
            .sum::<f64>()
            .sqrt()
            / x_ref.iter().map(|q| q * q).sum::<f64>().sqrt();
        (dx, resid(x) / r_ref - 1.0)
    };
    println!("# n={n} d={d} kind={kind} threads={threads}");
    println!("method,s,b,m,t_sketch,t_qr,t_lsqr,t_total,iters,rel_dx,resid_ratio_minus_1");
    println!("dgels,,,,,,,{t_gels:.4},,0,0");
    {
        let mut t_ne = f64::INFINITY;
        let mut x_ne = Ok(Vec::new());
        for _ in 0..reps {
            let t0 = Instant::now();
            x_ne = lapack::normal_eq(n, d, &a, &rhs);
            t_ne = t_ne.min(t0.elapsed().as_secs_f64());
        }
        match x_ne {
            Ok(x) => {
                let (dx, rr) = errs(&x);
                println!("normal_eq,,,,,,,{t_ne:.4},,{dx:.2e},{rr:.2e}");
            }
            // Not positive definite numerically: the method fails on this problem.
            Err(k) => println!("normal_eq,,,,,,,{t_ne:.4},,failed (dpotrf info = {k}),"),
        }
    }

    let variants: Vec<(usize, usize, Option<usize>, &str)> = configs
        .iter()
        .flat_map(|&(s, b, q)| match q {
            Some(_) => vec![(s, b, q, "seeded")],
            None => vec![(s, b, q, "sketch"), (s, b, q, "fused")],
        })
        .collect();
    for (s, b, q, variant) in variants {
        let m = s * b;
        let mut best: Option<(f64, f64, f64, lsqr::LsqrResult)> = None;
        for rep in 0..reps {
            let t0 = Instant::now();
            let mut sa = match q {
                Some(q) => sketch::apply_seeded(&a, n, d, s, b, &urandom_seed(4 * q), threads),
                None => sketch::apply(&a, n, d, s, b, 0xC0FFEE + rep as u64, threads),
            };
            let t1 = Instant::now();
            lapack::geqrf(m, d, &mut sa);
            let t2 = Instant::now();
            let res = if variant != "sketch" {
                fused::lsqr_fused(&a, n, d, &sa, m, &rhs, 1e-14, 1000, threads)
            } else {
                lsqr::lsqr(&a, n, d, &sa, m, &rhs, 1e-14, 1000)
            };
            let t3 = Instant::now();
            let ts = (
                (t1 - t0).as_secs_f64(),
                (t2 - t1).as_secs_f64(),
                (t3 - t2).as_secs_f64(),
            );
            if best
                .as_ref()
                .is_none_or(|b| ts.0 + ts.1 + ts.2 < b.0 + b.1 + b.2)
            {
                best = Some((ts.0, ts.1, ts.2, res));
            }
        }
        let (ts, tq, tl, res) = best.unwrap();
        let (dx, rr) = errs(&res.x);
        println!(
            "{variant},{s},{b},{m},{ts:.4},{tq:.4},{tl:.4},{:.4},{},{dx:.2e},{rr:.2e}",
            ts + tq + tl,
            res.iters
        );
    }
}
