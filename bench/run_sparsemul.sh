#!/usr/bin/env bash
# Benchmark for crates/sparsemul against FLINT's nmod_mpoly_mul.
# Numbers of record come from macOS native; on the NixOS VM the output is tagged "vm" (reference).
#
# Requirements: cargo (Rust 1.85 or later) and, for the baseline, a C compiler plus FLINT 3
# found through pkg-config or Homebrew. Either run inside `nix develop`, or on macOS without Nix:
#   brew install flint pkg-config
# Without FLINT only sparsemul is measured (a warning is printed).
#
# Usage: bench/run_sparsemul.sh
#   env: REPS=3, THREADS="1 <perf cores>", TAG=..., ONLY="pow 8 8" (a single instance)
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

# Locate FLINT: pkg-config first, then Homebrew prefixes.
FLINT_FLAGS=""
FLINT_VERSION=""
if command -v pkg-config >/dev/null 2>&1 && pkg-config --exists flint; then
  FLINT_FLAGS=$(pkg-config --cflags --libs flint)
  FLINT_VERSION="$(pkg-config --modversion flint) (pkg-config)"
elif command -v brew >/dev/null 2>&1 && brew --prefix flint >/dev/null 2>&1 \
    && [ -d "$(brew --prefix flint)/include" ]; then
  for pkg in flint gmp mpfr; do
    prefix=$(brew --prefix "$pkg")
    FLINT_FLAGS="$FLINT_FLAGS -I$prefix/include -L$prefix/lib"
  done
  FLINT_FLAGS="$FLINT_FLAGS -lflint -lmpfr -lgmp"
  FLINT_VERSION="$(brew list --versions flint) (Homebrew)"
fi
HAVE_FLINT=0
if [ -n "$FLINT_FLAGS" ]; then
  # shellcheck disable=SC2086
  if cc -O2 -o target/flint_mpoly_mul bench/baselines/flint_mpoly_mul.c $FLINT_FLAGS; then
    HAVE_FLINT=1
  fi
fi
if [ "$HAVE_FLINT" = 0 ]; then
  echo "warning: FLINT not found or the baseline failed to build; measuring sparsemul only" >&2
  echo "         (macOS: brew install flint pkg-config)" >&2
fi
{
  echo "# $(date -u +%FT%TZ) $(uname -srm)"
  echo "# $(rustc --version)"
  if [ "$HAVE_FLINT" = 1 ]; then
    echo "# flint $FLINT_VERSION, cc: $(cc --version | head -1)"
  else
    echo "# flint: not available (baseline skipped)"
  fi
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
# Instances repeated with coefficients modulo other primes (the product is then computed modulo
# two or three NTT primes at once): MODULUS FAMILY NVARS K [TERMS].
MOD_INSTANCES=(
  "2305843009213693951 pow 6 14"   # 2^61 - 1: three NTT primes
  "2305843009213693951 pow 8 10"
  "2305843009213693951 pow 10 8"
  "2305843009213693951 pow 12 6"
  "2305843009213693951 pow 4 30"
  "2305843009213693951 pearce 5 12"
  "2305843009213693951 rand 8 12 20000"
  "2147483647 pow 8 10"            # 2^31 - 1: two NTT primes
  "2147483647 pow 12 6"
)
# Instances repeated with integer coefficients (FLINT's fmpz_mpoly_mul; modulus column 0; the
# product is computed modulo one to three NTT primes): FAMILY NVARS K [TERMS].
INT_INSTANCES=(
  "pow 6 14"
  "pow 8 10"
  "pow 10 8"
  "pow 12 6"
  "pow 16 4"
  "pow 4 20"
  "pow 4 30"     # coefficients of the product beyond 128 bits
  "pearce 5 12"
  "pearce 5 16"
  "rand 8 12 20000"
  "rand 8 40 3000"
)
NTT_PRIME=4611615649683210241
if [ -n "${ONLY:-}" ]; then INSTANCES=("$ONLY"); MOD_INSTANCES=("2305843009213693951 $ONLY"); INT_INSTANCES=("$ONLY"); fi
echo "family,nvars,k,threads,len_f,len_g,len_h,algorithm,seconds,eval_check,modulus" > "$OUT.csv"
run_instance() {
  local modulus=$1 family=$2 nvars=$3 k=$4 terms=${5:-10000}
  for t in $THREADS; do
    for _ in $(seq "$REPS"); do
      if [ "$HAVE_FLINT" = 1 ]; then
        MODULUS=$modulus FLINT_DEFAULT_ONLY=1 ./target/flint_mpoly_mul "$family" "$nvars" "$k" "$t" 1 "$terms" | tee -a "$OUT.csv"
      fi
      # The output-sensitive method alone, then the automatic choice between it and the
      # classical method (algorithm names sparsemul[_mod] and auto[_mod]).
      for algo in sparse auto; do
        ALGO=$algo MODULUS=$modulus ./target/release/sparsemul_bench "$family" "$nvars" "$k" "$t" 1 "$terms" | grep -v '^#' | tee -a "$OUT.csv"
      done
    done
  done
}
for inst in "${INSTANCES[@]}"; do
  # shellcheck disable=SC2086
  run_instance "$NTT_PRIME" $inst
done
for inst in "${MOD_INSTANCES[@]}"; do
  # shellcheck disable=SC2086
  run_instance $inst
done
run_int_instance() {
  local family=$1 nvars=$2 k=$3 terms=${4:-10000}
  for t in $THREADS; do
    for _ in $(seq "$REPS"); do
      if [ "$HAVE_FLINT" = 1 ]; then
        INT=1 ./target/flint_mpoly_mul "$family" "$nvars" "$k" "$t" 1 "$terms" | grep -v '^#' | tee -a "$OUT.csv"
      fi
      for algo in sparse auto; do
        INT=1 ALGO=$algo ./target/release/sparsemul_bench "$family" "$nvars" "$k" "$t" 1 "$terms" | grep -v '^#' | tee -a "$OUT.csv"
      done
    done
  done
}
for inst in "${INT_INSTANCES[@]}"; do
  # shellcheck disable=SC2086
  run_int_instance $inst
done
