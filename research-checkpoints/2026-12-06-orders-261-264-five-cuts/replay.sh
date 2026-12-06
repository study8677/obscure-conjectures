#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
python3 -I scripts/cut.py | diff - certificates/cuts.txt
test "$(grep -c '^EXCLUDED$' certificates/cuts.txt)" = 5
echo 'Five order-261/264 rows excluded.'
