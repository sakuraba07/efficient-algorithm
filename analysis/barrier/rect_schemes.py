"""Optimistic ceiling on the gain of known bilinear schemes for an n x k times k x n product.

Reads the ranks of known schemes <x,y,z;r> from the front page of the Lille catalogue of fast
matrix multiplication algorithms (https://fmm.univ-lille.fr/, saved as HTML) and the measured
DGEMM and pass times from rect_gemm_floor.py. The rank is invariant under permutations of
(x,y,z), so every scheme can be used with any of its three dimensions as the inner split b; the
other two (a, c) split the outer dimensions, and rho = r / (a*c).

Lower bound on the time per output element of a recursive use of such schemes:
    T(k) = min(g(k), min over schemes of rho * T(k/b) + (rho - 1) * p)
g = measured DGEMM (linear interpolation in k), p = cheapest measured pass over the output.
Additions on the inputs, packing and temporaries are counted as free, so this is a ceiling on the
gain, not a prediction.

Usage: python3 analysis/barrier/rect_schemes.py catalogue.html bench/results/rect_gemm_floor_vm.csv
"""
import csv
import functools
import re
import sys

N = "16384"
K_MIN = 8  # smallest inner dimension measured


def load_ranks(path):
    with open(path, encoding="utf-8", errors="replace") as handle:
        text = handle.read()
    ranks = {}
    pattern = r"&lang;(\d+)&times;(\d+)&times;(\d+):(\d+)&rang;</a></td>.*?data-col=\"description\">(.*?)</td>"
    for x, y, z, r, desc in re.findall(pattern, text, flags=re.S):
        key = tuple(sorted((int(x), int(y), int(z))))
        ref = re.sub(r"<[^>]+>", "", desc).replace("&otimes;", "(x)").replace("&lang;", "<")
        ref = ref.replace("&rang;", ">").replace("&times;", "x").split("[")[0].strip()
        if key not in ranks or int(r) < ranks[key][0]:
            ranks[key] = (int(r), ref)
    return ranks


def load_times(path, threads):
    g, passes = {}, []
    with open(path) as handle:
        for row in csv.DictReader(handle):
            if row["threads"] != threads or row["n"] != N:
                continue
            if row["op"] == "dgemm":
                g[int(row["k"])] = float(row["ns_per_output_element"])
            else:
                passes.append(float(row["ns_per_output_element"]))
    return g, min(passes)


def interpolate(g, k):
    ks = sorted(g)
    for lo, hi in zip(ks, ks[1:]):
        if lo <= k <= hi:
            return g[lo] + (g[hi] - g[lo]) * (k - lo) / (hi - lo)
    raise ValueError(k)


def main(catalogue, timings):
    ranks = load_ranks(catalogue)
    print(f"# {len(ranks)} formats read from the catalogue")
    # Best rho for every inner split b: (rho, a, c, r, reference).
    best = {}
    for (x, y, z), (r, ref) in ranks.items():
        for b, a, c in ((x, y, z), (y, x, z), (z, x, y)):
            if b < 2 or r >= a * b * c:
                continue
            cand = (r / (a * c), a, c, r, ref)
            if b not in best or cand < best[b]:
                best[b] = cand
    print("\ninner_split,best_rho,rho_over_b,scheme,reference")
    for b in sorted(best):
        rho, a, c, r, ref = best[b]
        print(f"{b},{rho:.3f},{rho / b:.3f},<{a}x{b}x{c}:{r}>,{ref[:60]}")

    for threads in ("1", "6"):
        g, p = load_times(timings, threads)

        @functools.lru_cache(None)
        def t(k):
            options = [(interpolate(g, k), "dgemm")]
            for b, (rho, a, c, r, _) in best.items():
                if k / b >= K_MIN:
                    sub, plan = t(k / b)
                    options.append((rho * sub + (rho - 1) * p, f"<{a}x{b}x{c}:{r}> {plan}"))
            return min(options)

        print(f"\n# threads {threads}: pass {p:.3f} ns per output element")
        print("k,dgemm_ns,one_level_best_ratio,one_level_scheme,recursive_ratio,recursive_plan")
        for k in (32, 64, 128, 181, 256, 512, 1024):
            gk = interpolate(g, k)
            one = min(((rho * interpolate(g, k / b) + (rho - 1) * p) / gk, f"<{a}x{b}x{c}:{r}>")
                      for b, (rho, a, c, r, _) in best.items() if k / b >= K_MIN)
            rec, plan = t(k)
            print(f"{k},{gk:.3f},{one[0]:.3f},{one[1]},{rec / gk:.3f},{plan}")
        print("# break-even rho for an inner split b at k = 128 and 256:")
        for b in (2, 3, 4, 5, 6, 8, 12, 16):
            row = [f"{(interpolate(g, k) + p) / (interpolate(g, k / b) + p):.2f}"
                   for k in (128, 256) if k / b >= K_MIN]
            print(f"#   b={b}: {' '.join(row)}   best known rho {best[b][0]:.2f}")


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
