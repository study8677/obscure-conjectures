#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
own="$(pwd)"
base="$own/../2026-12-05-order-192-first"
compact="$own/../2026-12-05-order-192-degree29-first-batches"
small="$own/../2026-12-05-order-192-rank5-small-partitions"
split="$own/../2026-12-05-order-192-rank5-secondpair-104"
prior="$own/../2026-12-05-order-192-rank5-interior-lp-second"
t="$(mktemp -d)"; trap 'rm -rf "$t"' EXIT
sha256sum -c CHUNKS.sha256
cat cert-[0-9]* | zstd -dc | (cd "$t";tar -xf -)
(cd "$prior"; sha256sum -c CHUNKS.sha256 >&2;cat cert-[0-9]*) | zstd -dc | tar -xOf - ./c1_0_s3.jsonl > "$t/all.jsonl"
test "$(wc -l < "$t/all.jsonl")" -eq 750
test "$(wc -l < "$t/tail.jsonl")" -eq 1446
cat "$t/tail.jsonl" >> "$t/all.jsonl"
cp "$base/gram_frames.cpp" "$t/gram_frames.cpp"
(cd "$t"; patch -s < "$split/second-pair.patch")
g++ -O3 -std=c++17 "$t/gram_frames.cpp" -o "$t/gram"
g++ -O3 -std=c++17 "$small/short_dual_conditional_keep.cpp" -o "$t/short"
"$t/gram" 192_21_22_5 1 1 0 0 3 3 2>"$t/gram.log" |
 "$t/short" 61 60 keep 2>"$t/short.log" > "$t/retained.tsv"
grep -Eq 'bases 29196$' "$t/gram.log"
grep -Eq '^29196 rows, 27000 closed' "$t/short.log"
test "$(wc -l < "$t/retained.tsv")" -eq 2196
PYTHONPATH="$base:$compact" python3 "$small/scripts/verify_lp.py" "$t/retained.tsv" "$t/all.jsonl"
"$t/gram" 192_21_22_5 1 1 1 1 4 4 2>"$t/gram.log" |
 "$t/short" 61 60 keep 2>"$t/short.log" > "$t/retained.tsv"
grep -Eq 'bases 1921$' "$t/gram.log"
grep -Eq '^1921 rows, 1872 closed' "$t/short.log"
test "$(wc -l < "$t/retained.tsv")" -eq 49
PYTHONPATH="$base:$compact" python3 "$small/scripts/verify_lp.py" "$t/retained.tsv" "$t/c1_1_s4.jsonl"
for first in 0 1;do
 "$t/gram" 192_21_22_5 1 1 "$first" "$first" 5 5 > "$t/empty.tsv" 2>"$t/gram.log"
 grep -Eq 'bases 0$' "$t/gram.log"
 test ! -s "$t/empty.tsv"
done
