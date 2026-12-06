#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
python3 -I scripts/cut.py | diff - certificates/cut.txt
grep -Fx 'EXCLUDED' certificates/cut.txt
