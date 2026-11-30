"""Integer (fixed-point, round-up) evaluation of the SparseStack certificate.

Mirrors the planned Lean checker: every weight of J and every iterate is rounded *up* to a
multiple of 2^-P, so the result is a rigorous upper bound on d * energy(d, s, b, q). All
arithmetic is on Python ints. Each sqrt(x) with x = num/den is bounded by r/2^P where r is the
least integer with r^2 * den >= num * 4^P.
"""
import math
from fractions import Fraction


def sqrt_up(x: Fraction, P: int) -> int:
    """Least r with (r / 2^P)^2 >= x."""
    num, den = x.numerator, x.denominator
    t = num << (2 * P)
    r = math.isqrt(t // den)
    while r * r * den < t:
        r += 1
    return r


def div_up(a: int, b: int) -> int:
    return -(-a // b)


def marked_c(L, H):
    return max(L, H, L + H - 3)


def in_iq(q, L, H):
    return L >= 0 and H >= 0 and L % 2 == 0 and L + 2 * H <= 2 * q


def edges(d, s, b, L, H):
    """Forward edges out of source (L, H): list of (target, [sqrt arguments as Fractions]).
    The weight is (sum of sqrt of the arguments) / m."""
    m = s * b
    N = L + H
    out = [((L + 2, H), [Fraction((m + L) * (d + L + 1))])]
    if L >= 2:
        out.append(((L, H + 1), [Fraction((b - 1) * (2 * H + L) * (d + L - 1), 2),
                                 Fraction(L * L * (b - 1))]))
        out.append(((L - 2, H + 2), [Fraction(b * (b - 1) * (N - 1) * (2 * H + L), 2)]))
    if H >= 1:
        out.append(((L + 2, H - 1), [Fraction(b * N * (d + L + 1)), Fraction(b * H * (L + 2))]))
    return out


def weights(d, s, b, q, P):
    """Sparse majorant: W[i] = list of (j, w) with J[i][j] <= w / 2^P, diag included."""
    m = s * b
    W = {}
    st = [(L, H) for L in range(0, 2 * q + 1, 2) for H in range(q + 1) if L + 2 * H <= 2 * q]
    for x in st:
        W[x] = []
    for (L, H) in st:
        diag = (d + 2 * L - 1 if L > 0 else 0) + ((b - 1) * marked_c(L, H) if L > 0 and H > 0 else 0)
        if diag:
            W[(L, H)].append(((L, H), div_up(diag << P, m)))
        for t, args in edges(d, s, b, L, H):
            if t in W:
                w = div_up(sum(sqrt_up(a, P) for a in args), m)
                W[t].append(((L, H), w))
                W[(L, H)].append((t, w))
    return W


def certify(d, s, b, q, delta: Fraction, eps: Fraction, P=96):
    """Return (ok, upper bound of d*energy / (delta * eps^(2q)))."""
    W = weights(d, s, b, q, P)
    v = {x: 0 for x in W}
    v[(0, 0)] = 1 << P
    for _ in range(q):
        v = {i: div_up(sum(w * v[j] for j, w in W[i]), 1 << P) for i in W}
    lhs = d * sum(x * x for x in v.values())            # d * energy * 4^P (upper bound)
    rhs = delta * eps ** (2 * q) * (1 << (2 * P))
    return lhs <= rhs, float(Fraction(lhs) / rhs)
