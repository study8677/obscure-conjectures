#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
t=$(mktemp)
trap 'rm -f "$t"' EXIT
python3 -B scripts/check.py certificates replay >"$t"
diff -u certificates/certificate.json "$t"
printf '%s\n' 'Seven rank-64 rows excluded. High-root rank at most 63. 219 abstract rows remain.'
