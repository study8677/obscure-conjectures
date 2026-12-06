#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
python3 scripts/host_bounds.py |diff - certificates/host-input.txt
python3 scripts/check.py |diff - certificates/filtered.txt
cat certificates/filtered.txt
