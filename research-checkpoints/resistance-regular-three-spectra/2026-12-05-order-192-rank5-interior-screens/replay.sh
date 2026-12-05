#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
own="$(pwd)"
base="$own/../2026-12-05-order-192-first"
dual="$own/../2026-12-05-order-192-rank5-small-partitions"
t="$(mktemp -d)"; trap 'rm -rf "$t"' EXIT
sha256sum -c ARCHIVE.sha256
g++ -O3 -std=c++17 "$base/gram_frames.cpp" -o "$t/gram"
g++ -O3 -std=c++17 "$dual/short_dual_conditional_keep.cpp" -o "$t/short"
while read -r cut value total closed keep; do
 name="c${cut}_${value}"
 "$t/gram" 192_21_22_5 "$cut" "$cut" "$value" "$value" 2>"$t/g.log" |
   "$t/short" 61 60 2>"$t/s.log" |
   cmp - <(zstd -dc "$name.ledger.zst")
 grep -Eq "bases $total$" "$t/g.log"
 grep -Eq "^$total rows, $closed closed" "$t/s.log"
 test "$(zstd -dc "$name.ledger.zst" | grep -c ' KEEP$')" -eq "$keep"
done < PARTITIONS
