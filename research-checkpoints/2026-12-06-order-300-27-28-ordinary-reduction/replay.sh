#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
t=$(mktemp)
trap 'rm -f "$t"' EXIT
python3 -B scripts/check.py >"$t"
diff -u certificates/ordinary-modes.txt "$t"
tail -1 "$t"
