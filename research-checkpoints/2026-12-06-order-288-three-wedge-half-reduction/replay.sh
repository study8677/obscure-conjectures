#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
python3 -B scripts/check.py |diff - certificates/modes.txt
python3 -B scripts/finish.py |diff - certificates/structure.txt
cat certificates/structure.txt
