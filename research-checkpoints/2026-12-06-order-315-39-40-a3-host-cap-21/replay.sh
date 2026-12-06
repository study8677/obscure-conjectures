#!/bin/bash
set -euo pipefail
cd -- "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
python3 scripts/arithmetic.py
c++ -O2 -std=c++20 scripts/orbit.cpp -o "$tmp/orbit"
c++ -O2 -std=c++20 scripts/full.cpp -o "$tmp/full"
"$tmp/orbit" > "$tmp/small"
for i in 8 9 10; do
    "$tmp/full" "$i" | sort -u | python3 scripts/quotient.py > "$tmp/$i"
done
python3 scripts/screen.py "$tmp/small" "$tmp/8" "$tmp/9" "$tmp/10" > "$tmp/log"
cmp certificates/replay.txt "$tmp/log"
tail -9 "$tmp/log"
