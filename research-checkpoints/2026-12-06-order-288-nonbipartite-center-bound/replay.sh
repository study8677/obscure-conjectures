#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
python3 scripts/check.py |diff - certificates/bounds.txt
cat certificates/bounds.txt
