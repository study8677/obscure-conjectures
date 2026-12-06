#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
python3 -B scripts/census.py > "$d/census"
test -z "$(grep '^\[' "$d/census" || :)"
grep '^m ' "$d/census" > "$d/exception"
diff -u certificates/exception.txt "$d/exception"
python3 -B scripts/check.py certificates/residual.txt "$@"
