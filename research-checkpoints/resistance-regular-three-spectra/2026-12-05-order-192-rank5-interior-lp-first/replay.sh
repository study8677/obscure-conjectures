#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
own="$(pwd)"
base="$own/../2026-12-05-order-192-first"
compact="$own/../2026-12-05-order-192-degree29-first-batches"
small="$own/../2026-12-05-order-192-rank5-small-partitions"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
sha256sum -c CHUNKS.sha256
cat cert-[0-9]* | zstd -dc | (cd "$t";tar -xf -)
g++ -O3 -std=c++17 "$base/gram_frames.cpp" -o "$t/gram"
g++ -O3 -std=c++17 "$small/short_dual_conditional_keep.cpp" -o "$t/short"
"$t/gram" 192_21_22_5 1 1 2 2 2>"$t/gram.log" |
 "$t/short" 61 60 keep 2>"$t/short.log" > "$t/retained.tsv"
grep -Eq 'bases 113988$' "$t/gram.log"
grep -Eq '^113988 rows, 107785 closed' "$t/short.log"
test "$(wc -l < "$t/retained.tsv")" -eq 6203
while read -r chunk low high;do
 sed -n "${low},${high}p" "$t/retained.tsv" > "$t/selection.tsv"
 test "$(wc -l < "$t/selection.tsv")" -eq "$((high-low+1))"
 PYTHONPATH="$base:$compact" python3 "$small/scripts/verify_lp.py" "$t/selection.tsv" "$t/$chunk.jsonl"
done < "$t/COVERAGE"
