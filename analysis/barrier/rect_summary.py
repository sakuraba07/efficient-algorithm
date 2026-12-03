"""Summarize rect_gemm_floor.py output: ceiling on the speedup, and the largest rank ratio
rho = r / (a*c) that a one-level scheme <a,2,c;r> may have to break even.

A one-level scheme with inner split 2 costs at least rho * g(k/2) + (rho - 1) * pass per output
element (g = measured DGEMM time per output element, pass = cheapest measured pass over the
output; additions on the inputs are counted as free). It breaks even with DGEMM when
rho = (g(k) + pass) / (g(k/2) + pass).

Usage: python3 analysis/barrier/rect_summary.py bench/results/rect_gemm_floor_vm.csv
"""
import csv
import sys


def main(path):
    with open(path) as handle:
        rows = list(csv.DictReader(handle))
    d = {(r["threads"], r["n"], r["k"] or r["op"]): float(r["ns_per_output_element"]) for r in rows}
    print("threads,n,k,dgemm_ns,cheapest_pass_ns,ceiling_speedup,break_even_rho")
    for threads in sorted({r["threads"] for r in rows}, key=int):
        for n in sorted({r["n"] for r in rows}, key=int):
            p = min(d[(threads, n, op)] for op in ("fill", "scal", "axpy"))
            for k in (16, 32, 64, 128, 256, 512, 1024):
                g, half = d[(threads, n, str(k))], d[(threads, n, str(k // 2))]
                print(f"{threads},{n},{k},{g:.3f},{p:.3f},{g / p:.1f},{(g + p) / (half + p):.2f}")


if __name__ == "__main__":
    main(sys.argv[1])
