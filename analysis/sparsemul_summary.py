"""Summarize a bench/results/sparsemul_*.csv file: minimum over repetitions, speedup over FLINT.

Usage: python3 analysis/sparsemul_summary.py bench/results/sparsemul_vm.csv
"""
import collections
import csv
import sys

NTT_PRIME = "4611615649683210241"


def main(path):
    best = collections.OrderedDict()
    checks = collections.defaultdict(set)
    reps = collections.Counter()
    spread = collections.defaultdict(list)
    for row in csv.DictReader(open(path)):
        modulus = row.get("modulus") or NTT_PRIME
        key = (modulus, row["family"], row["nvars"], row["k"], row["len_f"], row["len_g"],
               row["len_h"], row["threads"])
        algo = "flint" if row["algorithm"] == "default" else "ours"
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
    print("modulus,family,nvars,k,threads,len_f,len_h,collision_ratio,flint_s,ours_s,speedup")
    for key, v in best.items():
        modulus, family, nvars, k, lf, lg, lh, threads = key
        ratio = int(lf) * int(lg) / int(lh)
        flint = v.get("flint")
        ours = v.get("ours")
        speedup = f"{flint / ours:.2f}" if flint and ours else ""
        mod = "ntt" if modulus == NTT_PRIME else modulus
        print(f"{mod},{family},{nvars},{k},{threads},{lf},{lh},{ratio:.1f},"
              f"{flint if flint else ''},{ours if ours else ''},{speedup}")


if __name__ == "__main__":
    main(sys.argv[1])
