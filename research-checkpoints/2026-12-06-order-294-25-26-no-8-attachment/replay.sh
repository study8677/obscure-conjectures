#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
c++ -O2 -std=c++17 scripts/enumerate.cpp -o "$d/enum"
"$d/enum" > "$d/shapes" 2> "$d/counts"
python3 -B scripts/check.py "$d/shapes" certificates/dual.jsonl >> "$d/counts"
diff -u certificates/exact.txt "$d/counts"
cat "$d/counts"
