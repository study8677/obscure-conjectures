#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
own="$(pwd)"
base="$own/../2026-12-05-order-192-first"
compact="$own/../2026-12-05-order-192-degree29-first-batches"
small="$own/../2026-12-05-order-192-rank5-small-partitions"
first="$own/../2026-12-05-order-192-rank5-interior-lp-first"
second="$own/../2026-12-05-order-192-rank5-interior-lp-second"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
mkdir -p "$t"/{first,second,tail}
unpack() {
 (cd "$1";sha256sum -c CHUNKS.sha256 >&2;cat cert-[0-9]*) |
  zstd -dc | (cd "$2";tar -xf -)
}
unpack "$first" "$t/first"
unpack "$second" "$t/second"
unpack "$own" "$t/tail"
sha256sum -c LATE.sha256
cat late-[0-9]* | zstd -dc > "$t/tail/00001.jsonl"
cat "$t/first/00000.jsonl" "$t/tail/00001.jsonl" "$t/first/00002.jsonl" "$t/second/c1_2.jsonl" "$t/tail/"0000{4,5,6,7,8}.jsonl > "$t/all.jsonl"
test "$(wc -l < "$t/all.jsonl")" -eq 6203
g++ -O3 -std=c++17 "$base/gram_frames.cpp" -o "$t/gram"
g++ -O3 -std=c++17 "$small/short_dual_conditional_keep.cpp" -o "$t/short"
"$t/gram" 192_21_22_5 1 1 2 2 2>"$t/gram.log" |
 "$t/short" 61 60 keep 2>"$t/short.log" > "$t/retained.tsv"
grep -Eq 'bases 113988$' "$t/gram.log"
grep -Eq '^113988 rows, 107785 closed' "$t/short.log"
test "$(wc -l < "$t/retained.tsv")" -eq 6203
PYTHONPATH="$base:$compact" python3 "$small/scripts/verify_lp.py" "$t/retained.tsv" "$t/all.jsonl"
