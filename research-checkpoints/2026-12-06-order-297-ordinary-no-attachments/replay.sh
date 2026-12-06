#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
r=$(mktemp)
trap 'rm -f "$r"' EXIT
python3 -B scripts/check.py >"$r"
diff -u certificates/triangles.txt "$r"
printf '%s necessary triangle modes\n' "$(wc -l < "$r")"
