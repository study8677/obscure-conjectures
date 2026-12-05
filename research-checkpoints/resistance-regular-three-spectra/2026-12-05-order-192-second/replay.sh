#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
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
for c in 192_18_22_4 192_20_22_4;do
 case "$c" in
 192_18*) args=(4 39 153 4 8 345 15);;
 192_20*) args=(4 74 118 2 8 273 1);;
 esac
 ./gram "$c" > "GRAM_$c.in"
 ./cap "${args[@]}" "GRAM_$c.in" "CAP_$c.out" > "RED_$c.in"
 python3 "$p/certify_frames.py" "$c" "RED_$c.in" verify "FIN_$c.jsonl"
 ! grep -q '"OPEN"' "FIN_$c.jsonl"
done
echo "PASS: both additional rank-four cases excluded."
