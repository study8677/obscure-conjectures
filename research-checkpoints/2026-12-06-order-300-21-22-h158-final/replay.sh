#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
python3 -B scripts/weyl_centers.py >"$t/centers"
diff -u certificates/center-orbits.txt "$t/centers"
c++ -O3 -std=c++17 scripts/census.cpp -o "$t/census"
"$t/census" <"$t/centers" >"$t/roster" 2>"$t/stats"
diff -u certificates/census.txt "$t/stats"
up=../2026-12-06-order-300-21-22-h158-e7
if [ -f "$up/certificates/bases.txt" ]; then cmp "$up/certificates/bases.txt" certificates/e7-bases.txt; fi
python3 -B scripts/check.py certificates/e7-bases.txt "$t/roster"
