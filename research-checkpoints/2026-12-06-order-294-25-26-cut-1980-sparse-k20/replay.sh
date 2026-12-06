#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
python3 -B scripts/exception_cut1980_q.py > "$d/census"
grep '^m ' "$d/census" > "$d/out"
python3 -B scripts/pack.py "$d/census" >> "$d/out"
diff -u certificates/exact.txt "$d/out"
tail -2 "$d/out"
