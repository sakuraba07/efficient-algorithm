#!/usr/bin/env bash
# Fetch Lean-verified results related to algorithms / complexity / numerics.
#   - Palomar registry (all entries are Lean-kernel-checked at a pinned commit)
#   - whataifound.org entries graded "formal" (AI attribution + autonomy grade)
# Usage: survey/scripts/fetch.sh   (requires curl, jq)
set -euo pipefail
cd "$(dirname "$0")/.."
OUT=data
API=https://data.palomar-registry.org/api/v1/results

# MSC2020 prefixes: 68Q (complexity), 68W (algorithms), 65 (numerical analysis), 68R (discrete math in CS)
tmp=$(mktemp)
for msc in 68Q 68W 65 68R; do
  cursor=""
  while :; do
    url="$API?msc=$msc&trust=all"
    [[ -n $cursor ]] && url="$url&cursor=$cursor"
    resp=$(curl -fsS "$url")
    jq -c '.entries[]' <<<"$resp" >>"$tmp"
    cursor=$(jq -r '.next // empty' <<<"$resp")
    [[ -z $cursor ]] && break
  done
done
jq -s 'unique_by(.id) | sort_by(.published_at)' "$tmp" >"$OUT/palomar_algo.json"
rm -f "$tmp"
echo "palomar: $(jq length "$OUT/palomar_algo.json") entries"

curl -fsS https://raw.githubusercontent.com/yigitisik/whataifound/main/data/entries.json \
  | jq '[.[] | select(.verification == "formal")]' >"$OUT/whataifound_formal.json"
echo "whataifound (formal): $(jq length "$OUT/whataifound_formal.json") entries"

date -u +%Y-%m-%dT%H:%M:%SZ >"$OUT/FETCHED_AT"
