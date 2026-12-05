#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t=$(mktemp -d);trap 'rm -r -- "$t"' EXIT
g++ -O3 -std=c++17 -Werror=aggressive-loop-optimizations scripts/gram.cpp -o "$t/gram"
g++ -O3 -std=c++17 ../2026-12-05-order-198-rank-six-canonical/scripts/check_capacity.cpp -o "$t/check"
"$t/gram" 200_21_22_4 >"$t/rows" 2>"$t/gen"
"$t/check" 4 96 104 6 31 950 1 "$t/rows" <(zstd -dc certificates/CAP.zst) > "$t/retained" 2>"$t/log"
grep -Fx '200_21_22_4 min determinant 69737 bases 929' "$t/gen"
grep -Fx '929 checked, 339 kept' "$t/log"
PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=../2026-12-05-integral-audit-through149/scripts \
 python3 scripts/check_moments.py 200_21_22_4 "$t/retained" <(zstd -dc certificates/TAIL.zst)
test "$(wc -l < "$t/retained")" -eq 339
echo '339 exact moment or neighborhood witnesses verified'
