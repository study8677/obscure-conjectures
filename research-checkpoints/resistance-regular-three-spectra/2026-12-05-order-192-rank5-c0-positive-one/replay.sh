#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
own="$(pwd)"
base="$own/../2026-12-05-order-192-first"
compact="$own/../2026-12-05-order-192-degree29-first-batches"
shared="$own/../2026-12-05-order-192-rank5-small-partitions"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
sha256sum -c ARCHIVE.sha256
zstd -dc certificates.tar.zst | (cd "$t";tar -xf -)
g++ -O3 -std=c++17 "$base/gram_frames.cpp" -o "$t/gram"
g++ -O3 -std=c++17 "$shared/short_dual_conditional_keep.cpp" -o "$t/short"
cd "$t"
while read -r cut value total short_closed keep;do
 name="c${cut}_${value}"
 ./gram 192_21_22_5 "$cut" "$cut" "$value" "$value" 2> gram.log |
  ./short 61 60 keep > retained.tsv 2> short.log
 grep -Eq "bases $total$" gram.log
 grep -Eq "^$total rows, $short_closed closed" short.log
 test "$(wc -l < retained.tsv)" -eq "$keep"
 PYTHONPATH="$base:$compact" python3 "$shared/scripts/verify_lp.py" retained.tsv "$name.result.jsonl"
done < PARTITIONS
