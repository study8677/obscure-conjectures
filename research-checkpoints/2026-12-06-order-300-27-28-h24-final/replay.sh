#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
python3 -B scripts/weyl_centers.py >"$t/centers"
diff -u certificates/center-orbits.txt "$t/centers"
c++ -O3 -std=c++17 scripts/e7.cpp -o "$t/e7"
c++ -O3 -std=c++17 scripts/e8.cpp -o "$t/e8"
"$t/e7" >"$t/e7.raw"
grep -v '^COMP ' "$t/e7.raw" >"$t/e7.stats"
diff -u certificates/e7-census.txt "$t/e7.stats"
"$t/e8" <"$t/centers" >"$t/e8.raw" 2>"$t/e8.stats"
diff -u certificates/e8-census.txt "$t/e8.stats"
python3 -B scripts/check.py "$t/e7.raw" "$t/e8.raw" certificates
