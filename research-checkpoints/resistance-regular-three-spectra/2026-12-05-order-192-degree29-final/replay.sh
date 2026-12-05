#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
own="$(pwd)"
base="$own/../2026-12-05-order-192-first"
first="$own/../2026-12-05-order-192-degree29-first-batches"
second="$own/../2026-12-05-order-192-degree29-next-batches"
third="$own/../2026-12-05-order-192-degree29-third-batches"
fourth="$own/../2026-12-05-order-192-degree29-fourth-batches"
t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT
cd "$t"
n=0
for p in "$first" "$second" "$third" "$fourth" "$own";do
  n=$((n+1))
  (cd "$p";sha256sum -c CHUNKS.sha256 >&2;cat cert-[0-9]*) > "part-$n.tar.zst"
  awk -v f="part-$n.tar.zst" '{print $1 "  " f}' "$p/ARCHIVE.sha256" | sha256sum -c -
  zstd -dc "part-$n.tar.zst" | tar --keep-old-files -xf -
  rm "part-$n.tar.zst"
done
q=192_29_30_4
g++ -O3 -std=c++17 "$base/gram_frames.cpp" -o gram
g++ -O3 -std=c++17 "$base/verify_cap_fast.cpp" -o cap
./gram "$q" > raw.in
test "$(wc -l < raw.in)" -eq 491672
./cap 4 112 80 10 14 560 1 raw.in "CAP_$q.out" > reduced.in
test "$(wc -l < reduced.in)" -eq 300141
test "$(find . -maxdepth 1 -name 'compact-[0-9][0-9].jsonl' | wc -l)" -eq 31
pids=()
for i in $(seq 0 30);do
  s=$(printf '%02d' "$i")
  start=$((i*10000+1)); end=$((i*10000+10000))
  expected=10000; if [[ "$i" == 30 ]];then expected=141;fi
  sed -n "${start},${end}p;$((end+1))q" reduced.in > "batch-$s.in"
  test "$(wc -l < "batch-$s.in")" -eq "$expected"
  if [[ "$s" == 29 ]];then
    (PYTHONPATH="$base:$first" python3 "$own/verify_tail.py" "batch-$s.in" "compact-$s.jsonl" structural-tail.jsonl > "summary-$s.out"; rm "batch-$s.in") &
  else
    (PYTHONPATH="$base" python3 "$first/compact_frames.py" "$q" "batch-$s.in" verify "compact-$s.jsonl" > "summary-$s.out"; rm "batch-$s.in") &
  fi
  pids+=("$!")
  if [[ "${#pids[@]}" -eq "${JOBS:-5}" ]];then
    for pid in "${pids[@]}";do wait "$pid";done
    pids=()
  fi
done
for pid in "${pids[@]}";do wait "$pid";done
for i in $(seq 0 30);do s=$(printf '%02d' "$i");printf "%s " "$s";cat "summary-$s.out";done
echo 'PASS: complete exact exclusion of the degree-29/30 rank-four order-192 spectrum (300,141 retained bases).'
