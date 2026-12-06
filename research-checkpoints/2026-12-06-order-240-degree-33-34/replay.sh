#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
cd -- "$(dirname -- "$0")"
python3 scripts/check.py | diff - certificates/check.txt
python3 scripts/odd240_e7.py | diff - certificates/e7.txt
cat certificates/check.txt certificates/e7.txt
