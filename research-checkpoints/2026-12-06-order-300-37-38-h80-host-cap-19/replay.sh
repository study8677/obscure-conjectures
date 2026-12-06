#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
python3 -B scripts/check.py certificates/bounds.json
