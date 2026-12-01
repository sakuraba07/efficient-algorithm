#!/usr/bin/env bash
# Benchmark for crates/sparsemul against FLINT's nmod_mpoly_mul. Run inside `nix develop`.
# Numbers of record come from macOS native; on the NixOS VM the output is tagged "vm" (reference).
# Usage: bench/run_sparsemul.sh            (env: REPS=3, THREADS="1 <perf cores>", TAG=...)
# Needs about 4 GB of free memory.
set -euo pipefail
cd "$(dirname "$0")/.."
REPS=${REPS:-3}
if [ "$(uname -s)" = Darwin ]; then
  TAG=${TAG:-Darwin-$(uname -m)}
  CORES=$(sysctl -n hw.perflevel0.physicalcpu 2>/dev/null || sysctl -n hw.physicalcpu)
else
  TAG=${TAG:-vm}
  CORES=$(nproc)
fi
THREADS=${THREADS:-"1 $CORES"}
OUT=bench/results/sparsemul_${TAG}
mkdir -p bench/results target
cargo build --release -p sparsemul
# shellcheck disable=SC2046
cc -O2 -o target/flint_mpoly_mul bench/baselines/flint_mpoly_mul.c $(pkg-config --cflags --libs flint)
{
  echo "# $(date -u +%FT%TZ) $(uname -srm)"
  echo "# $(rustc --version)"
  echo "# flint $(pkg-config --modversion flint), cc: $(cc --version | head -1)"
  echo "# cargo profile: release (opt-level 3, lto fat, codegen-units 1); baseline: cc -O2"
  echo "# repetitions: $REPS, threads: $THREADS"
  if [ "$(uname -s)" = Darwin ]; then echo "# $(sysctl -n machdep.cpu.brand_string)"; fi
} > "$OUT.meta"
# FAMILY NVARS K [TERMS]; see bench/baselines/flint_mpoly_mul.c for the families.
INSTANCES=(
  "pow 6 14"     # many collisions: (1 + x1 + ... + xv)^k times itself plus one
  "pow 8 8"
  "pow 8 10"
  "pow 10 8"
  "pow 12 6"
  "pow 16 4"     # few collisions
  "pow 4 20"     # Fateman benchmark (FLINT uses its dense array method)
  "pow 4 30"
  "pearce 5 12"  # Monagan-Pearce sparse benchmark (few collisions)
  "pearce 5 16"
  "rand 8 12 20000"
  "rand 8 40 3000"  # almost no collisions
)
echo "family,nvars,k,threads,len_f,len_g,len_h,algorithm,seconds,eval_check" > "$OUT.csv"
for inst in "${INSTANCES[@]}"; do
  read -r family nvars k terms <<< "$inst"
  terms=${terms:-10000}
  for t in $THREADS; do
    for _ in $(seq "$REPS"); do
      FLINT_DEFAULT_ONLY=1 ./target/flint_mpoly_mul "$family" "$nvars" "$k" "$t" 1 "$terms" | tee -a "$OUT.csv"
      ./target/release/sparsemul_bench "$family" "$nvars" "$k" "$t" 1 "$terms" | grep -v '^#' | tee -a "$OUT.csv"
    done
  done
done
