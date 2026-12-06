#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
t=$(mktemp)
trap 'rm -f "$t"' EXIT
python3 -B scripts/check.py certificates >"$t"
diff -u certificates/exact.txt "$t"
head -3 "$t"
