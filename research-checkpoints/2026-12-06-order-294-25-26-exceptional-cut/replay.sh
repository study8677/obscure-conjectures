#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
python3 -B scripts/top.py > "$d/out"
python3 -B scripts/exceptionals.py > "$d/list"
grep -v '^\[' "$d/list" >> "$d/out"
python3 -B scripts/check.py "$d/list" >> "$d/out"
diff -u certificates/exact.txt "$d/out"
