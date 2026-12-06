#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
python3 -B scripts/check.py "${1:-certificates/transport.txt}" certificates/small.json
