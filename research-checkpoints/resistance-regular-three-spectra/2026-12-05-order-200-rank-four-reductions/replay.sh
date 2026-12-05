#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
(cd certificates; sha256sum -c SHA256SUMS)
t=$(mktemp -d);trap 'rm -r -- "$t"' EXIT
g++ -O3 -std=c++17 -Werror=aggressive-loop-optimizations ../2026-12-05-order-200-rank-three/scripts/gram.cpp -o "$t/gram"
g++ -O3 -std=c++17 ../2026-12-05-order-198-rank-six-canonical/scripts/check_capacity.cpp -o "$t/check"
"$t/gram" 200_27_28_4 >"$t/rows" 2>"$t/gen"
"$t/check" 4 76 124 3 9 336 1 "$t/rows" <(zstd -dc certificates/CAP.zst) > "$t/retained" 2>"$t/log"
grep -Fx '15952 checked, 13637 kept' "$t/log"
PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=../2026-12-05-integral-audit-through149/scripts \
 python3 scripts/check.py <(cat certificates/WITNESSES-* | zstd -dc) <"$t/retained"
python3 scripts/check_structure.py | cmp certificates/STRUCTURE.json -
