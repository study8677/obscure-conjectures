#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
own="$(pwd)"
base="$own/../2026-12-05-order-192-first"
t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT
sha256sum -c CHUNKS.sha256
cat cert-[0-9]* > "$t/cert.tar.zst";cp ARCHIVE.sha256 "$t/"
cd "$t";sha256sum -c ARCHIVE.sha256;zstd -dc cert.tar.zst | tar -xf -
q=192_21_22_4
g++ -O3 -std=c++17 "$base/gram_frames.cpp" -o gram
g++ -O3 -std=c++17 "$base/verify_cap_fast.cpp" -o cap
./gram "$q" > raw.in
test "$(wc -l < raw.in)" -eq 7121
./cap 4 144 48 4 8 240 1 raw.in CAP.out > reduced.in
test "$(wc -l < reduced.in)" -eq 6884
python3 "$base/certify_frames.py" "$q" reduced.in verify FIN.jsonl
PYTHONPATH="$base" python3 "$own/verify_conflicts.py" reduced.in FIN.jsonl TREE.jsonl INCLUDED
