#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
python3 -B scripts/check.py certificates replay >/dev/null
printf '%s\n' 'Seven rank-63 rows excluded. High-root rank at most 62. 212 abstract rows remain.'
