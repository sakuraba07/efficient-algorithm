"""Instance-specific failure bounds for SparseStack from the Lean-verified moment bound.

PALOMAR-2026-09-20-000005 (DiarHaidary/Improved-SparseStack-Constants @ 782e60fd) proves, for all
d >= 1, s >= 1, b >= 2, q and every isometry U (FullTheorem.moment_bound):

    E tr((U^T Pi^T Pi U - I)^(2q)) <= d * energy(d, s, b, q),

with energy = ||J_q^q e_0||^2 for the explicit retained-count matrix J_q (RetainedMatrix.lean).
By Markov, P(||G|| >= eps) <= d * energy / eps^(2q). This module evaluates that bound in floating
point (the Lean certificate will use rational upper bounds of the entries).
"""
import math

import numpy as np


def marked_c(L, H):
    return max(L, H, L + H - 3)


def states(q):
    return [(L, H) for L in range(0, 2 * q + 1, 2) for H in range(q + 1) if L + 2 * H <= 2 * q]


def j_matrix(d, s, b, q):
    m = s * b
    st = states(q)
    idx = {x: i for i, x in enumerate(st)}
    n = len(st)
    J = np.zeros((n, n))

    def add(t, src, w):
        if t in idx:
            J[idx[t], idx[src]] += w
            J[idx[src], idx[t]] += w

    for (L, H) in st:
        i = idx[(L, H)]
        diag = (d + 2 * L - 1 if L > 0 else 0) + ((b - 1) * marked_c(L, H) if L > 0 and H > 0 else 0)
        J[i, i] += diag / m
        N = L + H
        add((L + 2, H), (L, H), math.sqrt((m + L) * (d + L + 1)) / m)
        if L >= 2:
            add((L, H + 1), (L, H),
                (math.sqrt((b - 1) * (H + L / 2) * (d + L - 1)) + L * math.sqrt(b - 1)) / m)
            add((L - 2, H + 2), (L, H), math.sqrt(b * (b - 1) * (N - 1) * (H + L / 2)) / m)
        if H >= 1:
            add((L + 2, H - 1), (L, H),
                (math.sqrt(b * N * (d + L + 1)) + math.sqrt(b * H * (L + 2))) / m)
    return J, idx[(0, 0)]


def log_fails(d, s, b, eps, qmax):
    """[log(d * energy(d,s,b,q) / eps^(2q)) for q = 1..qmax].

    J_q is the principal submatrix of J_qmax on I_q (entries depend only on (L, H)), and a walk
    of q steps from the vacuum changes the grade L + 2H by at most 2 per step, so it stays in I_q.
    Hence J_q^q e_0 = J_qmax^q e_0 and one matrix serves every q.
    """
    J, v = j_matrix(d, s, b, qmax)
    x = np.zeros(J.shape[0])
    x[v] = 1.0
    logscale = 0.0
    out = []
    for q in range(1, qmax + 1):
        x = J @ x
        nrm = np.linalg.norm(x)
        logscale += math.log(nrm)
        x /= nrm
        out.append(math.log(d) + 2 * logscale - 2 * q * math.log(eps))
    return out


def best_q(d, s, b, eps, qmax=200):
    lf = log_fails(d, s, b, eps, qmax)
    i = int(np.argmin(lf))
    return lf[i], i + 1


def prescription(d, delta, eps):
    """The universal C=80, B=169/20 rule of the paper."""
    q = max(1, math.ceil(math.log(d / delta) / math.log(4)))
    s = math.ceil(169 / 20 * (2 * q + 1) / eps)
    b = math.ceil(80 * (d + 2 * q + 1) / eps**2 / s)
    return q, s, b, s * b


def ok(d, s, b, eps, delta, qmax=120):
    return best_q(d, s, b, eps, qmax)[0] <= math.log(delta)


def min_b(d, s, eps, delta, bmax=1 << 22):
    """Smallest b >= 2 (by bisection; the bound is monotone in practice) certifying delta."""
    if not ok(d, s, bmax, eps, delta):
        return None
    lo, hi = 2, bmax
    if ok(d, s, lo, eps, delta):
        return lo
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if ok(d, s, mid, eps, delta):
            hi = mid
        else:
            lo = mid
    return hi
