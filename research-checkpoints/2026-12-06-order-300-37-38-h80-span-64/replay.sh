#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
t=$(mktemp)
trap 'rm -f "$t"' EXIT
python3 -B scripts/check.py certificates replay >"$t"
diff -u certificates/certificate.json "$t"
printf '%s\n' 'Seven rank-65 abstract rows excluded; 226 remain; high-root rank at most 64.'
