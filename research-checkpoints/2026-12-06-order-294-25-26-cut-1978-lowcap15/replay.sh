#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
python3 -B scripts/even_q4_shapes.py > "$d/even"
python3 -B scripts/odd_q4_shapes.py > "$d/odd"
python3 -B scripts/check.py certificates/dual.jsonl "$d/even" "$d/odd" > "$d/out"
python3 -B scripts/bipart.py certificates/bipart-dual.jsonl >> "$d/out"
diff -u certificates/exact.txt "$d/out"
tail -3 "$d/out"
