"""Test a linear cost model with explicit constants against the measured sparsemul timings.

Each method gets a model  T = sum_j alpha_j * N_j  where the counts N_j are machine independent
(term products P = #f * #g, output terms t, box size of the dense array) and the unit costs
alpha_j are fitted. The test is leave-one-out: fit on all inputs but one, predict the held-out
input, report predicted / measured. A model passes if every held-out prediction is within 2x.

Usage: python3 analysis/barrier/model_test.py bench/results/sparsemul_Darwin-arm64.csv
"""
import collections
import csv
import math
import sys

import numpy as np
from scipy.optimize import least_squares

NTT_PRIME = "4611615649683210241"
RINGS = {NTT_PRIME: "ntt", "2305843009213693951": "2^61-1", "2147483647": "2^31-1", "0": "int"}
PASS = 2.0


def load(path):
    best = collections.defaultdict(dict)
    with open(path) as handle:
        for row in csv.DictReader(handle):
            name = row["algorithm"]
            algo = ("flint" if name.startswith("default") else
                    "auto" if name.startswith("auto") else "sparse")
            key = (RINGS[row.get("modulus") or NTT_PRIME], int(row["threads"]), row["family"],
                   int(row["nvars"]), int(row["k"]), int(row["len_f"]), int(row["len_g"]),
                   int(row["len_h"]))
            t = float(row["seconds"])
            best[key][algo] = min(best[key].get(algo, math.inf), t)
    return best


def box(family, nvars, k):
    """Size of the dense exponent box of the product (FLINT's array method works in it)."""
    if family == "pow":
        return (2 * k + 1) ** nvars
    if family == "pearce":
        return (6 * k + 1) ** 2 * (4 * k + 1) ** 3
    return (2 * k + 1) ** nvars  # rand: upper bound, far above the limit in every input here


def flint_uses_array(family, nvars, k, products):
    """The rule in FLINT's nmod_mpoly/mul.c as recorded in research/04."""
    b = box(family, nvars, k)
    return b < 2 ** 37 and b <= products / 32


def fit(features, times):
    """Non-negative unit costs minimizing the squared log error."""
    x = np.array(features, dtype=float)
    y = np.array(times, dtype=float)
    scale = y.mean() / np.maximum(x.mean(axis=0), 1e-300)
    best = None
    for start in (0.0, -2.0, 2.0, -5.0):
        def resid(theta):
            return np.log(x @ (scale * np.exp(theta))) - np.log(y)
        r = least_squares(resid, np.full(x.shape[1], start))
        if best is None or r.cost < best.cost:
            best = r
    return scale * np.exp(best.x)


def loo(rows, features):
    """rows: list of (label, feature vector, seconds). Returns (label, ratio) and the full fit."""
    out = []
    for i, (label, _, t) in enumerate(rows):
        rest = [r for j, r in enumerate(rows) if j != i]
        if len(rest) < len(features):
            out.append((label, math.nan))
            continue
        alpha = fit([r[1] for r in rest], [r[2] for r in rest])
        out.append((label, float(np.dot(alpha, rows[i][1])) / t))
    return out, fit([r[1] for r in rows], [r[2] for r in rows])


def report(title, names, rows):
    if len(rows) <= len(names):
        print(f"{title}: only {len(rows)} inputs, not testable")
        return None, {}
    ratios, alpha = loo(rows, names)
    worst = max(max(r, 1 / r) for _, r in ratios)
    costs = ", ".join(f"{n} {a * 1e9:.3g} ns" for n, a in zip(names, alpha))
    verdict = "PASS" if worst <= PASS else "FAIL"
    print(f"{title}: {verdict}, worst held-out error {worst:.2f}x, full fit: {costs}")
    for label, r in ratios:
        print(f"    {label:<14} predicted/measured {r:.2f}")
    return alpha, dict(ratios)


def main(path):
    data = load(path)
    for ring in ("ntt", "2^61-1", "int"):
        for threads in (1, 6):
            print(f"\n=== coefficients {ring}, {threads} thread(s) ===")
            heap1, heap2, arr, out1, out2, cls = [], [], [], [], [], []
            measured = {}
            for key, v in sorted(data.items()):
                r, th, family, nvars, k, lf, lg, lh = key
                if r != ring or th != threads:
                    continue
                label = f"{family}{nvars}-{k}"
                p = lf * lg
                ratio = p / lh
                measured[label] = (ratio, v.get("flint"), v.get("sparse"), v.get("auto"), p, lh)
                if "flint" in v:
                    if flint_uses_array(family, nvars, k, p):
                        arr.append((label, [p, box(family, nvars, k)], v["flint"]))
                    else:
                        heap1.append((label, [p], v["flint"]))
                        heap2.append((label, [p, lh], v["flint"]))
                if "sparse" in v:
                    out1.append((label, [lh], v["sparse"]))
                    out2.append((label, [lh, 1], v["sparse"]))
                if "auto" in v and ratio < 25:  # the automatic choice took the classical method
                    cls.append((label, [p, lh], v["auto"]))
            a_h1, _ = report("FLINT heap, T = a*P", ["a"], heap1)
            a_h2, r_h2 = report("FLINT heap, T = a*P + b*t", ["a", "b"], heap2)
            report("FLINT array, T = a*P + b*box", ["a", "b"], arr)
            a_o1, r_o1 = report("output-sensitive, T = c*t", ["c"], out1)
            a_o2, r_o2 = report("output-sensitive, T = c*t + fixed", ["c", "fixed"], out2)
            a_c, _ = report("classical (ours), T = a*P + b*t", ["a", "b"], cls)

            if a_h2 is not None and a_o1 is not None:
                star = (a_o1[0] - a_h2[1]) / a_h2[0]
                print(f"break-even collision ratio against FLINT's heap (full fit): {star:.1f}")
                print("held-out prediction of the speedup of the output-sensitive method:")
                agree = total = 0
                for label, (ratio, tf, ts, _, p, lh) in sorted(measured.items(),
                                                                key=lambda kv: -kv[1][0]):
                    if label not in r_h2 or label not in r_o1 or not tf or not ts:
                        continue
                    pred = (r_h2[label] * tf) / (r_o1[label] * ts)
                    meas = tf / ts
                    total += 1
                    agree += (pred > 1) == (meas > 1)
                    print(f"    {label:<14} R {ratio:7.1f}  predicted {pred:6.2f}  "
                          f"measured {meas:6.2f}  ratio {pred / meas:.2f}")
                print(f"    winner predicted correctly: {agree} of {total}")


if __name__ == "__main__":
    main(sys.argv[1])
