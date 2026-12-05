#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
own="$(pwd)"
base="$own/../2026-12-05-order-192-first"
compact="$own/../2026-12-05-order-192-degree29-first-batches"
small="$own/../2026-12-05-order-192-rank5-small-partitions"
split="$own/../2026-12-05-order-192-rank5-secondpair-104"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
sha256sum -c CHUNKS.sha256
cat cert-[0-9]* | zstd -dc | (cd "$t";tar -xf -)
cp "$base/gram_frames.cpp" "$t/gram_frames.cpp"
(cd "$t"; patch -s < "$split/second-pair.patch")
g++ -O3 -std=c++17 "$t/gram_frames.cpp" -o "$t/gram"
g++ -O3 -std=c++17 "$small/short_dual_conditional_keep.cpp" -o "$t/short"
run() {
 local part="$1" n="$2" closed="$3" keep="$4" lo="$5" hi="$6"
 shift 6
 "$t/gram" 192_21_22_5 1 1 "$@" 2>"$t/gram.log" | "$t/short" 61 60 keep 2>"$t/short.log" > "$t/retained.tsv"
 grep -Eq "bases $n$" "$t/gram.log"
 grep -Eq "^$n rows, $closed closed" "$t/short.log"
 test "$(wc -l < "$t/retained.tsv")" -eq "$keep"
 sed -n "${lo},${hi}p" "$t/retained.tsv" > "$t/selection.tsv"
 PYTHONPATH="$base:$compact" python3 "$small/scripts/verify_lp.py" "$t/selection.tsv" "$t/$part.jsonl"
}
run c1_2 113988 107785 6203 2251 3000 2 2
run c1_0_s3 29196 27000 2196 1 750 0 0 3 3
