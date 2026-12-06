#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
d=$(mktemp)
trap 'rm -f "$d"' EXIT
python3 -B scripts/check.py certificates/dual.jsonl > "$d"
diff -u certificates/exact.txt "$d"
cat "$d"
