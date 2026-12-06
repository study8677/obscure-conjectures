#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
p=$(mktemp)
trap 'rm -f "$p"' EXIT
python3 -B scripts/check.py >"$p"
diff -u certificates/exact.txt "$p"
cat "$p"
