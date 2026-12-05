#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t=$(mktemp -d);trap 'rm -r -- "$t"' EXIT
g++ -O3 -std=c++17 -Werror=aggressive-loop-optimizations scripts/gram.cpp -o "$t/gram"
g++ -O3 -std=c++17 ../2026-12-05-order-198-rank-six-canonical/scripts/check_capacity.cpp -o "$t/check"
"$t/gram" 200_27_28_2 >"$t/rows" 2>"$t/gen"
cmp "$t/rows" certificates/BASES.txt
"$t/check" 2 188 12 3 9 336 1 "$t/rows" certificates/PROJECTIONS.txt > "$t/remainder" 2>"$t/log"
test ! -s "$t/remainder"
grep -Fx '200_27_28_2 min determinant 5 bases 2' "$t/gen"
grep -Fx '2 checked, 0 kept' "$t/log"
