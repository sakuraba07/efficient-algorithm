"""Empirical (1 - delta)-quantile of ||U^T Pi^T Pi U - I||_2 for the SparseStack sketch.

Pi has s blocks of b rows; every column picks one uniform bucket and a uniform sign in each block,
with value +-1/sqrt(s). U is either coherent (the first d coordinate vectors, hardest for sparse
sketches) or a random orthonormal frame in dimension n.
"""
import numpy as np


def sketch_apply(U, s, b, rng):
    n, d = U.shape
    out = np.zeros((s * b, d))
    for blk in range(s):
        rows = blk * b + rng.integers(0, b, n)
        signs = rng.choice([-1.0, 1.0], n)
        np.add.at(out, rows, signs[:, None] * U)
    return out / np.sqrt(s)


def gram_err(U, s, b, rng):
    SU = sketch_apply(U, s, b, rng)
    G = SU.T @ SU - np.eye(U.shape[1])
    # Symmetric: spectral norm = max |eigenvalue|. (norm(G, 2) via gesdd sometimes returns NaN
    # on these integer-structured matrices with the reference LAPACK in nixpkgs.)
    return float(np.abs(np.linalg.eigvalsh(G)).max())


def quantile(d, s, b, delta, trials, coherent=True, n=None, seed=0):
    rng = np.random.default_rng(seed)
    if coherent:
        U = np.eye(d)
    else:
        U, _ = np.linalg.qr(rng.standard_normal((n, d)))
    errs = [gram_err(U, s, b, rng) for _ in range(trials)]
    return float(np.quantile(errs, 1 - delta))


def min_m(d, s, eps, delta, trials, **kw):
    """Smallest b (on a coarse geometric grid refined by bisection) with quantile < eps."""
    b = 2
    while quantile(d, s, b, delta, trials, **kw) >= eps:
        b *= 2
    lo, hi = b // 2, b
    while hi - lo > max(1, lo // 16):
        mid = (lo + hi) // 2
        if quantile(d, s, mid, delta, trials, **kw) < eps:
            hi = mid
        else:
            lo = mid
    return s * hi
