#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
python3 -B scripts/census.py > "$d/census"
grep '^m ' "$d/census" > "$d/out"
python3 -B scripts/pack.py "$d/census" >> "$d/out"
python3 -B scripts/last.py >> "$d/out"
diff -u certificates/exact.txt "$d/out"
tail -4 "$d/out"
