#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
python3 scripts/global_bound.py >"$t/bound"
cmp certificates/GLOBAL.json "$t/bound"
g++ -O3 -std=c++17 scripts/check.cpp -o "$t/check"
python3 scripts/input.py >"$t/all"
python3 scripts/select.py certificates/CASES.txt <"$t/all" >"$t/cases"
"$t/check" <"$t/cases" >"$t/out"
cmp certificates/ORDINARY.txt "$t/out"
awk 'NF!=8 || $8!=0 {bad=1} END{if(!NR || bad)exit 1}' "$t/out"
echo "Verified $(wc -l <"$t/out") ordinary local cases."
