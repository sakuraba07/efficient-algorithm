//! Microbenchmark of the GF(2^64) polynomial hash (ns per multiply-and-reduce).
use sketchls::gf64;
use std::time::Instant;
fn main() {
    let coeffs: Vec<u64> = (0..24).map(sketchls::sketch::mix64).collect();
    let xs: Vec<u64> = (0..1_000_000u64).collect();
    let mut out = vec![0u64; xs.len()];
    let t = Instant::now();
    gf64::poly_eval_many(&coeffs, &xs, &mut out);
    let dt = t.elapsed().as_secs_f64();
    println!(
        "batched: {:.1} ns/mulmod (checksum {})",
        dt * 1e9 / (24e6),
        out.iter().fold(0, |a, b| a ^ b)
    );
    let t = Instant::now();
    let mut acc = 0u64;
    for &x in &xs {
        acc ^= gf64::poly_eval(&coeffs, x);
    }
    let dt = t.elapsed().as_secs_f64();
    println!(
        "serial:  {:.1} ns/mulmod (checksum {acc})",
        dt * 1e9 / (24e6)
    );
    #[cfg(target_arch = "aarch64")]
    println!(
        "pmull detected: {}",
        std::arch::is_aarch64_feature_detected!("pmull")
    );
}
