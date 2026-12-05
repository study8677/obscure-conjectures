#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
own="$(pwd)"
base="$own/../2026-12-05-order-192-first"
t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT
sha256sum -c CHUNKS.sha256
cat cert-[0-9]* > "$t/cert.tar.zst"
cp ARCHIVE.sha256 "$t/"
cd "$t"
sha256sum -c ARCHIVE.sha256
zstd -dc cert.tar.zst | tar -xf -
g++ -O3 -std=c++17 "$base/gram_frames.cpp" -o gram
g++ -O3 -std=c++17 "$base/verify_cap_fast.cpp" -o cap
PYTHONPATH="$base" python3 "$own/test_bounds.py"
q=192_29_30_4
./gram "$q" > raw.in
test "$(wc -l < raw.in)" -eq 491672
./cap 4 112 80 10 14 560 1 raw.in "CAP_$q.out" > reduced.in
test "$(wc -l < reduced.in)" -eq 300141
for i in 0 1 4 5; do
  s=$(printf '%02d' "$i")
  start=$((i*10000+1))
  end=$((i*10000+10000))
  sed -n "${start},${end}p;$((end+1))q" reduced.in > batch.in
  test "$(wc -l < batch.in)" -eq 10000
  PYTHONPATH="$base" python3 "$own/compact_frames.py" "$q" batch.in verify "compact-$s.jsonl"
done
echo 'PASS: 40,000 retained bases in the specified two ranges, not the complete spectrum.'
