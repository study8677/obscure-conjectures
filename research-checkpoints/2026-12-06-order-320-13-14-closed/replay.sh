#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
export PYTHONDONTWRITEBYTECODE=1
${CXX:-c++} -std=c++17 -O3 scripts/census.cpp -o "$t/census"
${CXX:-c++} -std=c++17 -O3 scripts/audit.cpp -o "$t/audit"
{
  python3 scripts/modes.py
  for r in 6 7; do
    echo "Rank $r"
    python3 scripts/gen.py "$r" > "$t/slices"
    "$t/census" < "$t/slices" > "$t/main"
    awk 'NF != 4 {bad=1} END {exit bad}' "$t/main"
    cat "$t/main"
    "$t/audit" < "$t/slices"
  done
} > "$t/replay"
if [[ ${1:-} != --transcript ]]; then cmp certificates/replay.txt "$t/replay"; fi
cat "$t/replay"
