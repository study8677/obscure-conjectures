#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
t=$(mktemp)
trap 'rm -f "$t"' EXIT
python3 -B scripts/budget.py >"$t"
diff -u certificates/exact.txt "$t"
cat "$t"
