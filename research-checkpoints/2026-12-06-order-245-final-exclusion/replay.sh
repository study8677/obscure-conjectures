#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
python3 -I scripts/attachment.py | diff - certificates/attachment.txt
python3 -I scripts/pure.py | diff - certificates/pure.txt
echo 'Final order-245 row excluded.'
