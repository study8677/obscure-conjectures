#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
c++ -std=c++17 -O3 scripts/root-small.cpp -o "$d/root-small"
"$d/root-small" > "$d/small"
python3 -B scripts/shapes.py > "$d/medium"
python3 -B scripts/check.py "$d/small" "$d/medium" | diff -u certificates/exact.txt -
