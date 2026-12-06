#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
for i in 0 1 2 3; do
 python3 scripts/check.py "$i" |diff - "certificates/ledger-$i.txt"
 tail -1 "certificates/ledger-$i.txt"
done
