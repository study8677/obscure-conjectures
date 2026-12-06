#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
python3 scripts/cut.py | diff - certificates/cuts.txt
tail -1 certificates/cuts.txt
