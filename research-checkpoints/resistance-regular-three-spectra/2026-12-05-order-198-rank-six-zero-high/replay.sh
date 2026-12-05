#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t=$(mktemp -d); trap 'rm -r -- "$t"' EXIT
(cd certificates; sha256sum -c SHA256SUMS; cat ledger-* | tar -xf - -C "$t")
g++ -O3 -std=c++17 -Werror=aggressive-loop-optimizations ../2026-12-05-order-198-rank-six-canonical/scripts/gram.cpp -o "$t/gram"
g++ -O3 -std=c++17 ../2026-12-05-order-198-rank-six-canonical/scripts/check_capacity.cpp -o "$t/check"
while read -r c a b e n; do
 "$t/gram" 198_15_16_6 "$c" "$c" "$a" "$a" "$b" "$b" "$e" "$e" 2>"$t/gen" |
  "$t/check" 6 90 108 2 5 120 3 /dev/stdin <(zstd -dc "$t/p-$c-$a-$b-$e.cap.zst") >"$t/remaining" 2>"$t/log"
 test ! -s "$t/remaining"
 grep -Fx "198_15_16_6 min determinant 63 bases $n" "$t/gen"
 grep -Fx "$n checked, 0 kept" "$t/log"
done < certificates/COUNTS.tsv
