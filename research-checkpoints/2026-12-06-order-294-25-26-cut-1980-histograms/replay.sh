#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
python3 -B scripts/check.py 1980 certificates > "$tmp"
diff -u certificates/exact.txt "$tmp"
head -2 "$tmp"
