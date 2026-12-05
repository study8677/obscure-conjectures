#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
own="$(pwd)"
base="$own/../2026-12-05-order-192-first"
prior="$own/../2026-12-05-order-192-rank5-short-first"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
sha256sum -c ARCHIVE.sha256
zstd -dc second.zst > "$t/SECOND.out"
cd "$t"
(cd "$prior";sha256sum -c CHUNKS.sha256 >&2;cat cert-[0-9]*) > prior.tar.zst
awk '{print $1 "  prior.tar.zst"}' "$prior/ARCHIVE.sha256" | sha256sum -c -
zstd -dc prior.tar.zst | tar -xf - CAP.out SHORT.out
g++ -O3 -std=c++17 "$base/gram_frames.cpp" -o gram
g++ -O3 -std=c++17 "$base/verify_cap_fast.cpp" -o cap
g++ -O3 -std=c++17 "$prior/short_dual_caps.cpp" -o short0
g++ -O3 -std=c++17 "$own/short_dual_conditional.cpp" -o short1
./gram 192_21_22_5 1 1 -5 -5 | ./cap 5 84 108 4 8 240 1 /dev/stdin CAP.out > retained.in
test "$(wc -l < retained.in)" -eq 695410
./short0 14 15 < retained.in | cmp - SHORT.out
python3 "$own/select.py" SHORT.out < retained.in | ./short1 61 60 > replay.out
cmp SECOND.out replay.out
test "$(wc -l < replay.out)" -eq 61820
test "$(grep -c ' CLOSED$' replay.out)" -eq 47145
echo 'PASS: 47,145 additional exact closures in the first generator partition.'
