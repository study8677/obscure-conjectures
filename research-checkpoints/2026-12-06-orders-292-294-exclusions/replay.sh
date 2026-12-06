#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
python3 -B scripts/cuts.py | diff - certificates/cuts.txt
python3 scripts/rank_one.py | diff - certificates/rank_one.txt
echo 'Order 292 excluded; fourteen order-294 rows excluded.'
