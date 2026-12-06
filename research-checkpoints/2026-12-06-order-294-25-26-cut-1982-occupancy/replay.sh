#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
python3 -B scripts/check.py > "$tmp"
diff -u certificates/exact.txt "$tmp"
tail -1 "$tmp"
