#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
python3 -B scripts/check.py certificates >"$tmp"
diff -u certificates/remaining.txt "$tmp"
tail -1 "$tmp"
