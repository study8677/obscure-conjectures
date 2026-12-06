#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
python3 -B scripts/check.py certificates/zero-q.txt "$@"
