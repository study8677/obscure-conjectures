#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
python3 -B scripts/exception_cap17.py > "$d/census"
grep '^m ' "$d/census" > "$d/out"
python3 -B scripts/check.py "$d/census" certificates/dual.jsonl >> "$d/out"
diff -u certificates/exact.txt "$d/out"
tail -2 "$d/out"
