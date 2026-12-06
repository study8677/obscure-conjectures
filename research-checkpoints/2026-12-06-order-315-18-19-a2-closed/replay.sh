#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf -- "$t"' EXIT
python3 scripts/arithmetic.py
python3 scripts/ordinary.py > "$t/ordinary"
c++ -O2 -std=c++20 scripts/e7.cpp -o "$t/e7"
"$t/e7" > "$t/stars" 2> "$t/counts"
PYTHONDONTWRITEBYTECODE=1 python3 scripts/certify.py verify certificates/e7-cert.jsonl < "$t/stars" 2>> "$t/counts"
cat "$t/ordinary" >> "$t/counts"
cmp certificates/replay.txt "$t/counts"
cat "$t/counts"
