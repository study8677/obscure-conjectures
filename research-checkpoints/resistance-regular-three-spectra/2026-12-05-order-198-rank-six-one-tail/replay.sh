#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
s=../2026-12-05-order-198-rank-six-canonical/scripts
t=$(mktemp -d); trap 'rm -r -- "$t"' EXIT
(cd certificates; sha256sum -c SHA256SUMS)
g++ -O3 -std=c++17 -Werror=aggressive-loop-optimizations "$s/gram.cpp" -o "$t/gram"
g++ -O3 -std=c++17 "$s/check_capacity.cpp" -o "$t/check"
"$t/gram" 198_15_16_6 1 1 1 1 1 1 1 1 2>"$t/gen" |
 "$t/check" 6 90 108 2 5 120 3 /dev/stdin <(cat certificates/cap-* | zstd -dc) 2>"$t/cap" |
 python3 scripts/check_moments.py <(zstd -dc certificates/moment.jsonl.zst)
grep -Fx '198_15_16_6 min determinant 63 bases 164980' "$t/gen"
grep -Fx '164980 checked, 427 kept' "$t/cap"
