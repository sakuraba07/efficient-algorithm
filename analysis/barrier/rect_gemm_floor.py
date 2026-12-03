"""Ceiling on the gain of any algorithm for the product of an n x k and a k x n matrix (k small).

Any algorithm has to write the n*n output, so one pass over the output is a floor on its time.
This script measures DGEMM for that shape and three passes over an n x n array (fill: write only,
scal: read and write, axpy: read two and write one; all through the same BLAS or numpy) and prints
seconds and nanoseconds per output element. DGEMM time / pass time bounds the possible speedup.

The thread count is fixed by the environment (OPENBLAS_NUM_THREADS, OMP_NUM_THREADS) before numpy
is imported; pass it as the first argument so that it is recorded.

Usage: OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 analysis/barrier/rect_gemm_floor.py 1
"""
import sys
import time

import numpy as np
from scipy.linalg import blas

REPS = 3
SIZES = (4096, 8192, 16384)
INNER = (8, 16, 32, 64, 128, 256, 512, 1024)


def best(run):
    times = []
    for _ in range(REPS):
        start = time.perf_counter()
        run()
        times.append(time.perf_counter() - start)
    return min(times)


def main(threads):
    rng = np.random.default_rng(1)
    print("threads,n,k,op,seconds,ns_per_output_element")
    for n in SIZES:
        c = np.zeros((n, n), order="F")
        x = np.ones((n, n), order="F")
        flat_c = c.reshape(-1, order="F")
        flat_x = x.reshape(-1, order="F")
        passes = {
            "fill": lambda: c.fill(1.0),
            "scal": lambda: blas.dscal(1.0000001, flat_c),
            "axpy": lambda: blas.daxpy(flat_x, flat_c, a=0.5),
        }
        for name, run in passes.items():
            t = best(run)
            print(f"{threads},{n},,{name},{t:.4f},{t / n / n * 1e9:.3f}", flush=True)
        del x, flat_x
        for k in INNER:
            a = np.asfortranarray(rng.standard_normal((n, k)))
            b = np.asfortranarray(rng.standard_normal((k, n)))
            t = best(lambda: blas.dgemm(1.0, a, b, c=c, overwrite_c=True))
            print(f"{threads},{n},{k},dgemm,{t:.4f},{t / n / n * 1e9:.3f}", flush=True)
        del c, flat_c


if __name__ == "__main__":
    main(int(sys.argv[1]))
