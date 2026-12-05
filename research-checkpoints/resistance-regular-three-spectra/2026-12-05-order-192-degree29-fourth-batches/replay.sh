#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
own="$(pwd)"
base="$own/../2026-12-05-order-192-first"
prev="$own/../2026-12-05-order-192-degree29-first-batches"
t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT
sha256sum -c CHUNKS.sha256
cat cert-[0-9]* > "$t/cert.tar.zst"
cp ARCHIVE.sha256 "$t/"
cd "$t"
sha256sum -c ARCHIVE.sha256
zstd -dc cert.tar.zst | tar -xf -
cat "$prev"/cert-[0-9]* > prev.tar.zst
awk '{print $1 "  prev.tar.zst"}' "$prev/ARCHIVE.sha256" | sha256sum -c -
q=192_29_30_4
zstd -dc prev.tar.zst | tar -xf - "CAP_$q.out"
g++ -O3 -std=c++17 "$base/gram_frames.cpp" -o gram
g++ -O3 -std=c++17 "$base/verify_cap_fast.cpp" -o cap
./gram "$q" > raw.in
test "$(wc -l < raw.in)" -eq 491672
./cap 4 112 80 10 14 560 1 raw.in "CAP_$q.out" > reduced.in
test "$(wc -l < reduced.in)" -eq 300141
pids=()
for i in 16 17 18 19 20 21 22;do
  s=$(printf '%02d' "$i")
  start=$((i*10000+1)); end=$((i*10000+10000))
  sed -n "${start},${end}p;$((end+1))q" reduced.in > "batch-$s.in"
  test "$(wc -l < "batch-$s.in")" -eq 10000
  PYTHONPATH="$base" python3 "$prev/compact_frames.py" "$q" "batch-$s.in" verify "compact-$s.jsonl" > "summary-$s.out" &
  pids+=("$!")
done
for pid in "${pids[@]}";do wait "$pid";done
for s in 16 17 18 19 20 21 22;do printf "%s " "$s";cat "summary-$s.out";done
echo 'PASS: 70,000 retained bases in [160000,230000), not the complete spectrum.'
