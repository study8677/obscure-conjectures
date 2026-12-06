#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
python3 -I scripts/check.py | diff - certificates/bounds.txt
echo 'Order-256 12-high row excluded.'
