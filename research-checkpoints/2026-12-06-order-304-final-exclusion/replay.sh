#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
python3 scripts/ordinary.py |diff - certificates/ordinary.txt
python3 scripts/check.py |diff - certificates/cuts.txt
grep -xq EXCLUDED certificates/cuts.txt
cat certificates/cuts.txt
