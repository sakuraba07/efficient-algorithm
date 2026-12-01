#!/usr/bin/env bash
# Benchmark of record for crates/sketchls, on macOS native (Accelerate). Needs only cargo there
# (Rust 1.85 or later); Nix is optional. On Linux run inside `nix develop` (OpenBLAS).
# Usage: bench/run_sketchls.sh [N] [D]   (defaults: 1000000 200; needs about 4 GB of free memory)
set -euo pipefail
cd "$(dirname "$0")/.."
N=${1:-1000000}
D=${2:-200}
HOST=$(uname -s)-$(uname -m)
OUT=bench/results/sketchls_${HOST}_n${N}_d${D}
mkdir -p bench/results
cargo build --release -p sketchls
{
  echo "# $(date -u +%FT%TZ) $(uname -srm)"
  echo "# $(rustc --version)"
  echo "# cargo profile: release (opt-level 3, lto fat, codegen-units 1)"
  echo "# repetitions: ${REPS:-3} (minimum reported); threads: all available (see the CSV headers)"
  if [ "$(uname -s)" = Darwin ]; then
    echo "# $(sysctl -n machdep.cpu.brand_string), BLAS/LAPACK: Accelerate"
  else
    echo "# BLAS/LAPACK: OpenBLAS $(pkg-config --modversion openblas 2>/dev/null || echo unknown)"
  fi
} > "$OUT.meta"
# certified (d = 200, delta = 1/100; see lean-sparsestack/SparseStackCert/Instances.lean),
# heuristic (no guarantee), and the universal rule of the upstream theorem.
[ "$D" = 200 ] || echo "warning: the certified (s, b) pairs below are for d = 200 only" >&2
# S:B:Q = certified parameters with the seeded GF(2^64) hash of degree < 4Q (certified_seeded):
# the whole sketch, including its pseudo-randomness, is covered by the Lean theorem.
SEEDED="8:4096:5 16:1024:6 32:256:7"
CERT="16:742 32:675"
HEUR="8:100 1:12000 2:6000 4:3000"
RULE="180:151"
# Each S:B runs twice: "sketch" (two gemv per LSQR step) and "fused" (one pass over A);
# each S:B:Q runs once as "seeded" (one-pass LSQR).
for kind in gauss coherent illcond; do
  REPS=${REPS:-3} ./target/release/bench "$N" "$D" "$kind" $SEEDED $CERT $HEUR $RULE | tee "${OUT}_${kind}.csv"
done
