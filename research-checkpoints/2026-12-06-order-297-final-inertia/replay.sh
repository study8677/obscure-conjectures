#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
r=$(mktemp)
trap 'rm -f "$r"' EXIT
python3 -B scripts/check.py certificates >"$r"
diff -u certificates/results.txt "$r"
tail -1 "$r"
