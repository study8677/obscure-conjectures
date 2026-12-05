#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
own="$(pwd)"
base="$own/../2026-12-05-order-192-first"
small="$own/../2026-12-05-order-192-rank5-small-partitions"
compact="$own/../2026-12-05-order-192-degree29-first-batches"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
sha256sum -c CHUNKS.sha256
cat cert-[0-9]* | zstd -dc | (cd "$t";tar -xf -)
g++ -O3 -std=c++17 "$base/gram_frames.cpp" -o "$t/gram"
g++ -O3 -std=c++17 "$small/short_dual_conditional_keep.cpp" -o "$t/short"
while read -r name cut pair total kept verified;do
 "$t/gram" 192_21_22_5 "$cut" "$cut" "$pair" "$pair" 2>"$t/gram.log" |
  "$t/short" 61 60 keep > "$t/raw"
 grep -Eq "bases $total$" "$t/gram.log"
 test "$(wc -l < "$t/raw")" -eq "$kept"
 test "$(wc -l < "$t/$name.jsonl")" -eq "$verified"
 python3 "$own/scripts/select_sparse.py" "$t/raw" "$t/$name.jsonl" > "$t/selected"
 PYTHONPATH="$base:$compact" python3 "$small/scripts/verify_lp.py" "$t/selected" "$t/$name.jsonl"
done < "$t/COUNTS"
