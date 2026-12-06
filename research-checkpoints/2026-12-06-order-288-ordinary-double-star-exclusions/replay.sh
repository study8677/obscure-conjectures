#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
python3 -B scripts/check.py |diff - certificates/modes.txt
echo 'All eight ordinary mark ledgers reproduced.'
