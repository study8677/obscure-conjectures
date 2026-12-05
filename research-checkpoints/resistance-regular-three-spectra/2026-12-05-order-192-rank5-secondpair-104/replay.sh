#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
own="$(pwd)"
base="$own/../2026-12-05-order-192-first"
compact="$own/../2026-12-05-order-192-degree29-first-batches"
small="$own/../2026-12-05-order-192-rank5-small-partitions"
t="$(mktemp -d)"; trap 'rm -rf "$t"' EXIT
sha256sum -c ARCHIVE.sha256
cp "$base/gram_frames.cpp" "$t/gram_frames.cpp"
(cd "$t"; patch -s < "$own/second-pair.patch")
g++ -O3 -std=c++17 "$t/gram_frames.cpp" -o "$t/gram-pair"
g++ -O3 -std=c++17 "$small/short_dual_conditional_keep.cpp" -o "$t/short"
"$t/gram-pair" 192_21_22_5 1 1 0 0 4 4 2>"$t/gram.log" |
 "$t/short" 61 60 keep 2>"$t/short.log" > "$t/retained.tsv"
grep -Eq 'bases 2174$' "$t/gram.log"
grep -Eq '^2174 rows, 1920 closed' "$t/short.log"
test "$(wc -l < "$t/retained.tsv")" -eq 254
zstd -dc certificates.jsonl.zst > "$t/result.jsonl"
PYTHONPATH="$base:$compact" python3 "$small/scripts/verify_lp.py" "$t/retained.tsv" "$t/result.jsonl"
