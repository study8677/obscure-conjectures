#!/bin/sh
# Rebuild the profile census and verify the archived residual tables.
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
python3 -B scripts/census.py > "$d/census"
grep '^m ' "$d/census" > "$d/out"
python3 -B scripts/check.py "$d/census" certificates/dual.jsonl >> "$d/out"
diff -u certificates/exception.txt "$d/out"
tail -2 "$d/out"
python3 -B scripts/check_ledger.py "${1:-certificates/transport.txt.gz}" certificates/transport.sha256
