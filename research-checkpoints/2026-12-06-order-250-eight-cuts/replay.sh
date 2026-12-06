#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
python3 -I scripts/cut.py | diff - certificates/cuts.txt
test "$(grep -c '^EXCLUDED$' certificates/cuts.txt)" = 8
echo 'Eight order-250 rows excluded.'
