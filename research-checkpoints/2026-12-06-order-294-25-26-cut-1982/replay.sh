#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
python3 -B scripts/check.py 1984 certificates/dual.jsonl > "$tmp"
diff -u certificates/exact.txt "$tmp"
cat "$tmp"
