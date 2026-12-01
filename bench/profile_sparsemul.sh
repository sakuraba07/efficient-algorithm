#!/usr/bin/env bash
# Per-phase timings of crates/sparsemul for several thread counts (no baseline, cargo only).
# Used to find which phases stop scaling with the number of threads.
# Usage: bench/profile_sparsemul.sh        (env: REPS=3, THREADS="1 2 3 4 6 8", TAG=...)
set -euo pipefail
cd "$(dirname "$0")/.."
REPS=${REPS:-3}
if [ "$(uname -s)" = Darwin ]; then
  TAG=${TAG:-Darwin-$(uname -m)}
  CPU="$(sysctl -n machdep.cpu.brand_string), performance cores: $(sysctl -n hw.perflevel0.physicalcpu 2>/dev/null || echo ?), all cores: $(sysctl -n hw.physicalcpu)"
else
  TAG=${TAG:-vm}
  CPU="cores: $(nproc)"
fi
THREADS=${THREADS:-"1 2 3 4 6 8"}
OUT=bench/results/sparsemul_${TAG}_phases.txt
mkdir -p bench/results
cargo build --release -p sparsemul
{
  echo "# $(date -u +%FT%TZ) $(uname -srm)"
  echo "# $(rustc --version)"
  echo "# $CPU"
  echo "# cargo profile: release (opt-level 3, lto fat, codegen-units 1)"
  echo "# repetitions: $REPS, threads: $THREADS"
  echo "# each run prints a CSV line (see bench/run_sparsemul.sh) and a line with seconds per phase"
} > "$OUT"
# MODULUS FAMILY NVARS K (MODULUS "-" = the built-in NTT prime)
INSTANCES=(
  "- pow 8 10"
  "- pow 10 8"
  "- pow 4 20"
  "- pearce 5 12"
  "2305843009213693951 pow 8 10"
)
for inst in "${INSTANCES[@]}"; do
  read -r modulus family nvars k <<< "$inst"
  for t in $THREADS; do
    for _ in $(seq "$REPS"); do
      if [ "$modulus" = "-" ]; then
        ./target/release/sparsemul_bench "$family" "$nvars" "$k" "$t" | tee -a "$OUT"
      else
        MODULUS=$modulus ./target/release/sparsemul_bench "$family" "$nvars" "$k" "$t" | tee -a "$OUT"
      fi
    done
  done
done
