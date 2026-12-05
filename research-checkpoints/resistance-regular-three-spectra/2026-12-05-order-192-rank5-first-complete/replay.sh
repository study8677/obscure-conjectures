#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
own="$(pwd)"
base="$own/../2026-12-05-order-192-first"
compact="$own/../2026-12-05-order-192-degree29-first-batches"
prior="$own/../2026-12-05-order-192-rank5-short-first"
second="$own/../2026-12-05-order-192-rank5-conditional-first"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
sha256sum -c CHUNKS.sha256
cat cert-[0-9]* | zstd -dc > "$t/result.jsonl"
cd "$t"
(cd "$prior";sha256sum -c CHUNKS.sha256 >&2;cat cert-[0-9]*) > prior.tar.zst
awk '{print $1 "  prior.tar.zst"}' "$prior/ARCHIVE.sha256" | sha256sum -c -
(cd "$second"; sha256sum -c ARCHIVE.sha256)
zstd -dc prior.tar.zst | tar -xf - CAP.out SHORT.out
zstd -dc "$second/second.zst" > SECOND.out
g++ -O3 -std=c++17 "$base/gram_frames.cpp" -o gram
g++ -O3 -std=c++17 "$base/verify_cap_fast.cpp" -o cap
g++ -O3 -std=c++17 "$prior/short_dual_caps.cpp" -o short0
g++ -O3 -std=c++17 "$second/short_dual_conditional.cpp" -o short1
./gram 192_21_22_5 1 1 -5 -5 | ./cap 5 84 108 4 8 240 1 /dev/stdin CAP.out > retained.in
./short0 14 15 < retained.in | cmp - SHORT.out
python3 "$second/select.py" SHORT.out < retained.in | ./short1 61 60 | cmp - SECOND.out
python3 "$own/scripts/select_final.py" SHORT.out SECOND.out < retained.in > final.tsv
PYTHONPATH="$base:$compact" python3 "$own/scripts/verify_lp.py" final.tsv result.jsonl
echo 'PASS: entire cut-1 first pairing -5 partition, not entire spectrum.'
