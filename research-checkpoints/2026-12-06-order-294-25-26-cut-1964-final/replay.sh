#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
ledger=${1:-../2026-12-06-order-294-25-26-cut-1964-transport/certificates/exact.txt.gz}
d=$(mktemp)
trap 'rm -f "$d"' EXIT
python3 -B scripts/check_ledger.py "$ledger" certificates/residual.sha256 >"$d"
diff -u certificates/scope.txt "$d"
cat "$d"
