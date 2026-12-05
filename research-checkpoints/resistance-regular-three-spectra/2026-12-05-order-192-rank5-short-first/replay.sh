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
cd "$t";sha256sum -c ARCHIVE.sha256;zstd -dc cert.tar.zst | tar -xf -
g++ -O3 -std=c++17 "$base/gram_frames.cpp" -o gram
g++ -O3 -std=c++17 "$base/verify_cap_fast.cpp" -o cap
g++ -O3 -std=c++17 "$own/short_dual_caps.cpp" -o short-dual
./gram 192_21_22_5 1 1 -5 -5 | ./cap 5 84 108 4 8 240 1 /dev/stdin CAP.out | ./short-dual 14 15 > replay.out
cmp SHORT.out replay.out
test "$(wc -l < replay.out)" -eq 695410
test "$(grep -c ' CLOSED$' replay.out)" -eq 633590
echo 'PASS: checked one generator partition, not the full rank-five spectrum.'
