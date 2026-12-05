#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=../2026-12-05-order-192-first
fast=../2026-12-05-order-192-rank5-gram-prefix-intervals
ref=../2026-12-05-order-192-rank5-small-partitions
moment=../2026-12-05-order-192-rank5-dual-moment-counts
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
sha256sum -c ARCHIVE.sha256
python3 "$fast/scripts/make_gram_prefix.py" "$src/gram_frames.cpp" "$t/gram.cpp" --pair-ranges
g++ -std=c++17 -O3 "$t/gram.cpp" -o "$t/gram"
g++ -std=c++17 -O3 "$ref/short_dual_conditional_keep.cpp" -o "$t/short"
g++ -std=c++17 -O3 "$moment/short_dual_moments.cpp" -o "$t/moment"
while read -r side lo hi n hash;do
 "$t/gram" 192_21_22_5 0 0 -6 -6 "$lo" "$hi" | "$t/short" 61 60 keep > "$t/retained"
 test "$(sha256sum "$t/retained" | cut -d ' ' -f1)" = "$hash"
 test "$(wc -l < "$t/retained")" -eq "$n"
 cut -f1 "$t/retained" | cmp - <(zstd -dc "$side.retained.zst")
 cut -f2- "$t/retained" | "$t/moment" 61 60 > "$t/status"
 cmp "$t/status" <(zstd -dc "$side.moment.zst")
 awk '$1!=NR-1 || $2!="CLOSED" {exit 2}' "$t/status"
done < COUNTS
