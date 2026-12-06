#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
c++ -O3 -std=c++17 scripts/bounds.cpp -o "$t/bounds"
for x in ordinary attachment; do python3 -I "scripts/$x.py" |diff - "certificates/$x.txt"; done
python3 -I scripts/incidences.py |"$t/bounds" |diff - certificates/bounds.txt
test "$(awk '$NF!=0{n++} END {print n+0}' certificates/bounds.txt)" = 0
echo 'Order-270 degree-33/34 row excluded.'
