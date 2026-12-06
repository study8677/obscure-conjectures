#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
python3 -B scripts/census.py > "$d/census"
test -z "$(grep '^\[' "$d/census" || :)"
grep '^m ' "$d/census" > "$d/out"
diff -u certificates/census.txt "$d/out"
python3 -B scripts/check.py certificates/hist.txt "$@"
