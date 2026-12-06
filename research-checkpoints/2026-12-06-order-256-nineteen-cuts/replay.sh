#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
python3 -I scripts/cut.py | diff - certificates/cuts.txt
test "$(grep -c '^EXCLUDED$' certificates/cuts.txt)" = 19
echo 'Nineteen order-256 rows excluded.'
