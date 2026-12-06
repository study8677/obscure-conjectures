#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
python3 -B scripts/check.py > "$tmp"
python3 -B scripts/local.py certificates/dual.jsonl >> "$tmp"
diff -u certificates/exact.txt "$tmp"
cat "$tmp"
