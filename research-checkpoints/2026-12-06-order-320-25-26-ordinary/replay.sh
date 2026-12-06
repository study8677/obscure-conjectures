#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
export PYTHONDONTWRITEBYTECODE=1
c++ -std=c++17 -O3 scripts/census.cpp -o "$t/census"
c++ -std=c++17 -O3 scripts/audit.cpp -o "$t/audit"
python3 scripts/gen.py > "$t/slices"
{
 "$t/census" < "$t/slices" > "$t/c"
 awk 'NF != 4 {bad=1} END {exit bad}' "$t/c"
 cat "$t/c"
 "$t/audit" < "$t/slices"
 python3 scripts/attachment.py
} > "$t/report"
if [[ $# -eq 0 ]]; then cmp certificates/replay.txt "$t/report"; fi
cat "$t/report"
