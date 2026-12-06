#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
c++ -O3 -std=c++17 scripts/cutfast.cpp -o "$d/cut"
"$d/cut" 1976 > "$d/hist" 2> "$d/screen"
diff -u certificates/screen.txt "$d/screen"
python3 -B scripts/check.py 1976 "$d/hist" certificates > "$d/out"
diff -u certificates/exact.txt "$d/out"
head -1 "$d/out"
