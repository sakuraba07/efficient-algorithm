//! Benchmark driver. Prints CSV lines compatible with `bench/baselines/flint_mpoly_mul.c`:
//! `family,nvars,k,threads,len_f,len_g,len_h,algorithm,seconds,eval_check,modulus`
//! followed by a `#` comment line with the per-phase breakdown.
//!
//! With `MODULUS=p` in the environment the coefficients are taken modulo the prime `p` instead of
//! the built-in NTT prime (algorithm name `sparsemul_mod`). `ALGO=auto` chooses between the
//! output-sensitive and the classical method by the estimated collision ratio (`auto`, `auto_mod`);
//! `ALGO=classical` forces the classical method.
use sparsemul::field::Q;
use sparsemul::mul::{Options, mul_auto, mul_auto_mod, mul_sparse, mul_sparse_mod};
use sparsemul::poly::{
    SplitMix, add_constant_mod, pearce_mod, power_of_linear_mod, random_poly_mod,
};
use std::time::Instant;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 4 {
        eprintln!(
            "usage: {} FAMILY NVARS K [THREADS] [SEED] [TERMS] [ALPHA] [REPEATS]",
            args[0]
        );
        std::process::exit(1);
    }
    let family = args[1].as_str();
    let nvars: usize = args[2].parse().unwrap();
    let k: u32 = args[3].parse().unwrap();
    let threads: usize = args.get(4).map_or(1, |s| s.parse().unwrap());
    let seed: u64 = args.get(5).map_or(1, |s| s.parse().unwrap());
    let terms: usize = args.get(6).map_or(10000, |s| s.parse().unwrap());
    let alpha: f64 = args.get(7).map_or(1.0, |s| s.parse().unwrap());
    let repeats: usize = args.get(8).map_or(1, |s| s.parse().unwrap());
    let cap: f64 = args.get(9).map_or(2.4, |s| s.parse().unwrap());

    let algo = std::env::var("ALGO").unwrap_or_else(|_| "sparse".into());
    if std::env::var("INT").is_ok() {
        return main_int(family, nvars, k, threads, seed, terms, repeats, &algo);
    }
    let modulus: u64 = std::env::var("MODULUS").map_or(Q, |s| s.parse().unwrap());
    let (f, g) = if family == "pow" {
        let f = power_of_linear_mod(nvars, k, modulus);
        let g = add_constant_mod(&f, 1, modulus);
        (f, g)
    } else if family == "pearce" {
        assert_eq!(nvars, 5, "pearce needs NVARS = 5");
        pearce_mod(k, modulus)
    } else {
        let mut rng = SplitMix(seed);
        let f = random_poly_mod(nvars, k, terms, &mut rng, modulus);
        let g = random_poly_mod(nvars, k, terms, &mut rng, modulus);
        (f, g)
    };
    let mut s = SplitMix(12345);
    let point: Vec<u64> = (0..nvars).map(|_| s.next() % modulus).collect();

    for rep in 0..repeats {
        let opts = Options {
            threads,
            alpha,
            seed: 0x5EED + rep as u64,
            multiplicity_cap: cap,
            threshold: if algo == "classical" {
                f64::INFINITY
            } else {
                Options::default().threshold
            },
            ..Options::default()
        };
        let t0 = Instant::now();
        let (h, st) = match (algo.as_str(), modulus == Q) {
            ("sparse", true) => mul_sparse(&f, &g, &opts),
            ("sparse", false) => mul_sparse_mod(&f, &g, modulus, &opts),
            (_, true) => mul_auto(&f, &g, &opts),
            (_, false) => mul_auto_mod(&f, &g, modulus, &opts),
        }
        .expect("multiplication failed");
        let name = match (algo.as_str(), modulus == Q) {
            ("sparse", true) => "sparsemul",
            ("sparse", false) => "sparsemul_mod",
            ("classical", true) => "classical",
            ("classical", false) => "classical_mod",
            (_, true) => "auto",
            (_, false) => "auto_mod",
        };
        let secs = t0.elapsed().as_secs_f64();
        println!(
            "{family},{nvars},{k},{threads},{},{},{},{},{secs:.4},{},{modulus}",
            f.len(),
            g.len(),
            h.len(),
            name,
            h.evaluate_mod(&point, modulus)
        );
        let rounds: Vec<String> = st
            .rounds
            .iter()
            .map(|r| {
                format!(
                    "2^{}:{}+{}/{}u",
                    r.log_n, r.direct, r.peeled, r.unresolved_buckets
                )
            })
            .collect();
        println!(
            "# method {} est_terms {:.0} estimate {:.3} classical {:.3} unpack {:.3} scale {:.3} tables {:.3} extra {:.3} crt {:.3} fill {:.3} fwd {:.3} pointwise {:.3} inv {:.3} subtract {:.3} \
             scan {:.3} peel {:.3} sort {:.3} verify {:.3} | rounds {}",
            st.method,
            st.estimated_terms,
            st.t_estimate,
            st.t_classical,
            st.t_unpack,
            st.t_scale,
            st.t_tables,
            st.t_extra,
            st.t_crt,
            st.t_fill,
            st.t_forward,
            st.t_pointwise,
            st.t_inverse,
            st.t_subtract,
            st.t_scan,
            st.t_peel,
            st.t_sort,
            st.t_verify,
            rounds.join(" ")
        );
    }
}

/// Largest prime below `2^63`: polynomials with coefficients of absolute value below half of it
/// are generated modulo this prime and lifted to the integers.
const P63: u64 = 9223372036854775783;

/// The integer variant (`INT=1`): the same families over the integers, algorithm name
/// `sparsemul_int`, modulus column 0, checksum modulo the NTT prime.
#[allow(clippy::too_many_arguments)]
fn main_int(
    family: &str,
    nvars: usize,
    k: u32,
    threads: usize,
    seed: u64,
    terms: usize,
    repeats: usize,
    algo: &str,
) {
    use sparsemul::int::{IntPoly, mul_auto_int, mul_sparse_int, wide_to_i128};
    // Lift from residues modulo P63; the same polynomial modulo the NTT prime must agree, which
    // shows that no coefficient exceeded the range.
    let lift = |big: &sparsemul::poly::SparsePoly, small: &sparsemul::poly::SparsePoly| {
        let f = IntPoly::from_residues(big, P63);
        let same = f.exps == small.exps
            && f.coeffs
                .iter()
                .zip(&small.coeffs)
                .all(|(c, s)| (*c as i128).rem_euclid(Q as i128) as u64 == *s);
        assert!(same, "coefficients do not fit in 63 bits");
        f
    };
    let (f, g) = if family == "pow" {
        let f = lift(
            &power_of_linear_mod(nvars, k, P63),
            &power_of_linear_mod(nvars, k, Q),
        );
        let mut terms: Vec<(Vec<u32>, i64)> = f
            .exps
            .chunks_exact(nvars)
            .zip(&f.coeffs)
            .map(|(e, c)| (e.to_vec(), *c))
            .collect();
        terms.push((vec![0; nvars], 1));
        let g = IntPoly::from_terms(nvars, terms);
        (f, g)
    } else if family == "pearce" {
        assert_eq!(nvars, 5, "pearce needs NVARS = 5");
        let (fb, gb) = pearce_mod(k, P63);
        let (fs, gs) = pearce_mod(k, Q);
        (lift(&fb, &fs), lift(&gb, &gs))
    } else {
        let mut rng = SplitMix(seed);
        let draw = |rng: &mut SplitMix| {
            let list = (0..terms)
                .map(|_| {
                    let mut left = k as u64;
                    let mut e = vec![0u32; nvars];
                    for ej in e.iter_mut() {
                        let mut x = rng.next() % (left + 1);
                        if rng.next() % 2 == 1 {
                            x /= 2;
                        }
                        *ej = x as u32;
                        left -= x;
                    }
                    let c = (rng.next() % (1 << 31)) as i64 - (1 << 30);
                    (e, if c >= 0 { c + 1 } else { c })
                })
                .collect();
            IntPoly::from_terms(nvars, list)
        };
        let f = draw(&mut rng);
        let g = draw(&mut rng);
        (f, g)
    };
    let mut s = SplitMix(12345);
    let point: Vec<u64> = (0..nvars).map(|_| s.next() % Q).collect();
    for rep in 0..repeats {
        let opts = Options {
            threads,
            seed: 0x5EED + rep as u64,
            threshold: if algo == "classical" {
                f64::INFINITY
            } else {
                Options::default().threshold
            },
            ..Options::default()
        };
        let t0 = Instant::now();
        let (h, st) = if algo == "sparse" {
            mul_sparse_int(&f, &g, &opts)
        } else {
            mul_auto_int(&f, &g, &opts)
        }
        .expect("multiplication failed");
        let name = match algo {
            "sparse" => "sparsemul_int",
            "classical" => "classical_int",
            _ => "auto_int",
        };
        let secs = t0.elapsed().as_secs_f64();
        println!(
            "{family},{nvars},{k},{threads},{},{},{},{name},{secs:.4},{},0",
            f.len(),
            g.len(),
            h.len(),
            h.evaluate_mod(&point, Q)
        );
        let beyond = h
            .coeffs
            .iter()
            .filter(|c| wide_to_i128(**c).is_none())
            .count();
        println!(
            "# method {} estimate {:.3} classical {:.3} unpack {:.3} extra {:.3} crt {:.3} fwd {:.3} inv {:.3} scan {:.3} peel {:.3} sort {:.3} verify {:.3} | coefficients beyond 128 bits: {beyond}",
            st.method,
            st.t_estimate,
            st.t_classical,
            st.t_unpack,
            st.t_extra,
            st.t_crt,
            st.t_forward,
            st.t_inverse,
            st.t_scan,
            st.t_peel,
            st.t_sort,
            st.t_verify
        );
    }
}
