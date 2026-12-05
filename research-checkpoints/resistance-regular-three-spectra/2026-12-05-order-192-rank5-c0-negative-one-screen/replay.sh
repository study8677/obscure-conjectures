#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
own="$(pwd)"
base="$own/../2026-12-05-order-192-first"
small="$own/../2026-12-05-order-192-rank5-small-partitions"
t="$(mktemp -d)"; trap 'rm -rf "$t"' EXIT
sha256sum -c ARCHIVE.sha256
g++ -O3 -std=c++17 "$base/gram_frames.cpp" -o "$t/gram"
g++ -O3 -std=c++17 "$small/short_dual_conditional_keep.cpp" -o "$t/short"
"$t/gram" 192_21_22_5 0 0 -1 -1 2>"$t/g.log" |
 "$t/short" 61 60 keep 2>"$t/s.log" | cut -f1 > "$t/replay.txt"
grep -Eq 'bases 257645$' "$t/g.log"
grep -Eq '^257645 rows, 249150 closed' "$t/s.log"
test "$(wc -l < "$t/replay.txt")" -eq 8495
cmp "$t/replay.txt" <(zstd -dc retained-indices.txt.zst)
