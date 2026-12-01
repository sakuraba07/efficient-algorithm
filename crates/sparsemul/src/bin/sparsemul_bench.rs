//! Benchmark driver. Prints CSV lines compatible with `bench/baselines/flint_mpoly_mul.c`:
//! `family,nvars,k,threads,len_f,len_g,len_h,algorithm,seconds,eval_check`
//! followed by a `#` comment line with the per-phase breakdown.
use sparsemul::field::Q;
use sparsemul::mul::{Options, mul_sparse};
use sparsemul::poly::{SplitMix, add_constant, pearce, power_of_linear, random_poly};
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

    let (f, g) = if family == "pow" {
        let f = power_of_linear(nvars, k);
        let g = add_constant(&f, 1);
        (f, g)
    } else if family == "pearce" {
        assert_eq!(nvars, 5, "pearce needs NVARS = 5");
        pearce(k)
    } else {
        let mut rng = SplitMix(seed);
        let f = random_poly(nvars, k, terms, &mut rng);
        let g = random_poly(nvars, k, terms, &mut rng);
        (f, g)
    };
    let mut s = SplitMix(12345);
    let point: Vec<u64> = (0..nvars).map(|_| s.next() % Q).collect();

    for rep in 0..repeats {
        let opts = Options {
            threads,
            alpha,
            seed: 0x5EED + rep as u64,
            multiplicity_cap: cap,
            ..Options::default()
        };
        let t0 = Instant::now();
        let (h, st) = mul_sparse(&f, &g, &opts).expect("multiplication failed");
        let secs = t0.elapsed().as_secs_f64();
        println!(
            "{family},{nvars},{k},{threads},{},{},{},sparsemul,{secs:.4},{}",
            f.len(),
            g.len(),
            h.len(),
            h.evaluate(&point)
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
            "# scale {:.3} tables {:.3} fill {:.3} fwd {:.3} pointwise {:.3} inv {:.3} subtract {:.3} \
             scan {:.3} peel {:.3} sort {:.3} verify {:.3} | rounds {}",
            st.t_scale,
            st.t_tables,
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
