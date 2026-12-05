#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
own="$(pwd)"
p="$(pwd)/../2026-12-05-order-192-first"
t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT
sha256sum -c CHUNKS.sha256
cat cert-[0-9]* > "$t/cert.tar.zst"
cp ARCHIVE.sha256 "$t/"
cd "$t"
sha256sum -c ARCHIVE.sha256
zstd -dc cert.tar.zst | tar -xf -
g++ -O3 -std=c++17 "$p/gram_frames.cpp" -o gram
g++ -O3 -std=c++17 "$p/verify_cap_fast.cpp" -o cap
c=192_28_30_4
./gram "$c" > "GRAM_$c.in"
test "$(wc -l < "GRAM_$c.in")" -eq 49296
./cap 4 42 150 8 14 609 1 "GRAM_$c.in" "CAP_$c.out" > "RED_$c.in"
test "$(wc -l < "RED_$c.in")" -eq 29433
python3 "$p/certify_frames.py" "$c" "RED_$c.in" verify "FIN_$c.jsonl"
PYTHONPATH="$p" python3 "$own/verify_tail.py" "RED_$c.in" "FIN_$c.jsonl" FORCED.json
echo 'PASS: degree 28/30 rank-four case excluded.'
