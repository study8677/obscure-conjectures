#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
own="$(pwd)"
base="$own/../2026-12-05-order-192-first"
prior="$own/../2026-12-05-order-192-degree21-rank4-integer"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
bash "$prior/replay.sh" | tee "$t/prior.out"
grep -Fx 'Remaining retained bases: [1851, 2620, 2647, 2741, 4815, 6634, 6705]' "$t/prior.out" > /dev/null
cd "$t"
cat "$prior"/cert-[0-9]* > prior.tar.zst
awk '{print $1 "  prior.tar.zst"}' "$prior/ARCHIVE.sha256" | sha256sum -c -
zstd -dc prior.tar.zst | tar -xf - CAP.out
q=192_21_22_4
g++ -O3 -std=c++17 "$base/gram_frames.cpp" -o gram
g++ -O3 -std=c++17 "$base/verify_cap_fast.cpp" -o cap
./gram "$q" > raw.in
test "$(wc -l < raw.in)" -eq 7121
./cap 4 144 48 4 8 240 1 raw.in CAP.out > reduced.in
test "$(wc -l < reduced.in)" -eq 6884
PYTHONPATH="$base" python3 "$own/scripts/replay.py" reduced.in
echo 'PASS: multiplicity-four degree-21/22 spectrum excluded.'
