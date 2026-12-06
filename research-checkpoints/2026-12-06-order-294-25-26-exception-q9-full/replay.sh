#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
python3 -B scripts/census.py > "$d/in"
grep '^m ' "$d/in" > "$d/out"
python3 -B scripts/check.py "$d/in" certificates/dual.jsonl >> "$d/out"
diff -u certificates/exception.txt "$d/out"
tail -2 "$d/out"
