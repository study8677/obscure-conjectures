#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
python3 -B scripts/even_q4_shapes.py > "$d/even"
python3 -B scripts/odd_q4_shapes.py > "$d/odd"
tail -1 "$d/even" > "$d/out"
tail -1 "$d/odd" >> "$d/out"
python3 -B scripts/small.py certificates/dual.jsonl "$d/even" "$d/odd" >> "$d/out"
python3 -B scripts/exception_cut1980_q.py > "$d/exceptionals"
python3 -B scripts/pack.py "$d/exceptionals" >> "$d/out"
diff -u certificates/exact.txt "$d/out"
tail -3 "$d/out"
