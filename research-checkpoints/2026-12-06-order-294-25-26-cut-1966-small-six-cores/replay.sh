#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
python3 -B scripts/core_check.py 13 certificates/core-q13.jsonl
python3 -B scripts/core_check.py 16 certificates/core-q16.jsonl
