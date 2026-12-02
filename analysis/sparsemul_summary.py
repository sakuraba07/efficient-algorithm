"""Summarize a bench/results/sparsemul_*.csv file: minimum over repetitions, speedup over FLINT.

"sparse" is the output-sensitive method alone, "auto" the automatic choice between it and the
classical method. Modulus "int" marks integer coefficients (FLINT's fmpz_mpoly_mul).

Usage: python3 analysis/sparsemul_summary.py bench/results/sparsemul_vm.csv
"""
import collections
import csv
import sys

NTT_PRIME = "4611615649683210241"


def speedup(flint, x):
    return f"{flint / x:.2f}" if flint and x else ""


def main(path):
    best = collections.OrderedDict()
    checks = collections.defaultdict(set)
    reps = collections.Counter()
    spread = collections.defaultdict(list)
    with open(path) as handle:
        rows = list(csv.DictReader(handle))
    for row in rows:
        modulus = row.get("modulus") or NTT_PRIME
        key = (modulus, row["family"], row["nvars"], row["k"], row["len_f"], row["len_g"],
               row["len_h"], row["threads"])
        name = row["algorithm"]
        algo = "flint" if name.startswith("default") else "auto" if name.startswith("auto") else "ours"
        t = float(row["seconds"])
        best.setdefault(key, {})
        best[key][algo] = min(best[key].get(algo, float("inf")), t)
        checks[key[:7]].add(row["eval_check"])
        reps[(key, algo)] += 1
        spread[(key, algo)].append(t)
    bad = [k for k, v in checks.items() if len(v) > 1]
    print(f"# {path}: repetitions {sorted(set(reps.values()))}, checksum mismatches: {bad}")
    worst = max(max(v) / min(v) for v in spread.values())
    print(f"# largest max/min over repetitions: {worst:.2f}")
    print("modulus,family,nvars,k,threads,len_f,len_h,collision_ratio,flint_s,sparse_s,auto_s,"
          "speedup_sparse,speedup_auto")
    for key, v in best.items():
        modulus, family, nvars, k, lf, lg, lh, threads = key
        ratio = int(lf) * int(lg) / int(lh)
        flint = v.get("flint")
        ours = v.get("ours")
        auto = v.get("auto")
        mod = "ntt" if modulus == NTT_PRIME else "int" if modulus == "0" else modulus

        print(f"{mod},{family},{nvars},{k},{threads},{lf},{lh},{ratio:.1f},"
              f"{flint or ''},{ours or ''},{auto or ''},{speedup(flint, ours)},{speedup(flint, auto)}")


if __name__ == "__main__":
    main(sys.argv[1])
