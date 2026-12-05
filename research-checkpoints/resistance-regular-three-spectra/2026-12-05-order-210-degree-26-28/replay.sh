#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
python3 scripts/verify.py | cmp certificates/VERIFIED.txt -
g++ -O3 -std=c++17 scripts/directions.cpp -o "$t/check"
python3 scripts/roots.py | "$t/check" >"$t/directions" 2>"$t/counts"
cmp certificates/DIRECTIONS.txt "$t/directions"
cmp certificates/COUNTS.txt "$t/counts"
echo 'Order-210 degree-26/28 spectrum excluded.'
