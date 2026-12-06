#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
python3 -I scripts/cut.py |diff - certificates/cuts.txt
test "$(grep -c '^EXCLUDED$' certificates/cuts.txt)" = 5
python3 -I scripts/rankone.py |diff - certificates/rankone.txt
echo 'Six exclusions at orders 272, 273, and 275 replayed.'
