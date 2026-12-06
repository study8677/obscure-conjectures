#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
r=$(mktemp)
trap 'rm -f "$r"' EXIT
python3 -B scripts/check.py certificates >"$r"
diff -u certificates/residual.txt "$r"
printf '%s actual residual spectra at order 300\n' "$(wc -l < "$r")"
