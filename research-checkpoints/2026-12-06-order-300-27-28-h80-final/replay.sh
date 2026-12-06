#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
t=$(mktemp)
trap 'rm -f "$t"' EXIT
python3 -B scripts/check.py >"$t"
diff -u certificates/check.txt "$t"
cat "$t"
