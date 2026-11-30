"""Instance evaluation of the Lean-verified rerandomized Walsh SRHT moment bound.

PALOMAR-2026-09-09-000003 (DiarHaidary/Rerandomized-Subsampled-Trigonometric-Transforms
@ 929653a0), Theorem 2: for every q >= 1,
    E tr(E^(2q)) <= d [6 sqrt(D/m) + 9 D/m]^(2q),  D = d + 27 q^3.
Markov gives P(||E|| >= eps) <= d ([6 sqrt(D/m) + 9 D/m] / eps)^(2q). For given (d, eps, delta)
we find the smallest m for which some q makes this <= delta (the fixed-size theorem then needs
a further comparison step, so this is a lower bound on what the route can certify).
"""
import math


def min_m(d, eps, delta, qmax=60):
    best = math.inf
    for q in range(1, qmax + 1):
        D = d + 27 * q**3
        t = eps * (delta / d) ** (1 / (2 * q))   # need 6x + 9x^2 <= t with x = sqrt(D/m)
        x = (-6 + math.sqrt(36 + 36 * t)) / 18
        best = min(best, D / x**2)
    return best


def rule(d, eps, delta):
    q = math.ceil(math.log(4 * d / delta) / (2 * math.log(2)))
    return math.ceil(8192 * (d + 27 * q**3) / eps**2)


if __name__ == '__main__':
    for d in (10, 100, 1000):
        for eps in (0.5, 0.9):
            m = min_m(d, eps, 0.01)
            print(f'd={d:5d} eps={eps}: rule M={rule(d, eps, 0.01):.3g} ({rule(d, eps, 0.01)/d:.3g}d)'
                  f'  instance-best m={m:.3g} ({m/d:.3g}d)')
