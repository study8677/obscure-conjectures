#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
own="$(pwd)"
base="$own/../2026-12-05-order-192-first"
compact="$own/../2026-12-05-order-192-degree29-first-batches"
small="$own/../2026-12-05-order-192-rank5-small-partitions"
previous="$own/../2026-12-05-order-192-rank5-c0-zero-lp-first"
second="$own/../2026-12-05-order-192-rank5-c0-zero-lp-second"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
mkdir -p "$t"/{previous,second,new}
unpack() {
 (cd "$1";sha256sum -c CHUNKS.sha256 >&2;cat cert-[0-9]*) | zstd -dc | (cd "$2";tar -xf -)
}
unpack "$previous" "$t/previous"
unpack "$second" "$t/second"
unpack "$own" "$t/new"
cat "$t/previous/00000.jsonl" "$t/new/00000.tail.jsonl" "$t/previous/00001.jsonl" "$t/second/00002.jsonl" "$t/new/00003.jsonl" > "$t/all.jsonl"
test "$(wc -l < "$t/all.jsonl")" -eq 2792
g++ -O3 -std=c++17 "$base/gram_frames.cpp" -o "$t/gram"
g++ -O3 -std=c++17 "$small/short_dual_conditional_keep.cpp" -o "$t/short"
"$t/gram" 192_21_22_5 0 0 0 0 2>"$t/gram.log" |
 "$t/short" 61 60 keep 2>"$t/short.log" > "$t/retained.tsv"
grep -Eq 'bases 120680$' "$t/gram.log"
grep -Eq '^120680 rows, 117888 closed' "$t/short.log"
test "$(wc -l < "$t/retained.tsv")" -eq 2792
PYTHONPATH="$base:$compact" python3 "$small/scripts/verify_lp.py" "$t/retained.tsv" "$t/all.jsonl"
