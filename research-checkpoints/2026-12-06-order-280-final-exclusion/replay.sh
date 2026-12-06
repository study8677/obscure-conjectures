#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
c++ -O3 -std=c++17 scripts/bounds.cpp -o "$t/bounds"
python3 -I scripts/ordinary.py |diff - certificates/ordinary.txt
python3 -I scripts/incidence-280-17-18.py |"$t/bounds" |diff - certificates/bounds.txt
python3 -I scripts/structure.py certificates/bounds.txt |diff - certificates/structure.txt
python3 scripts/blocks.py certificates/blocks.jsonl |diff - certificates/blocks.txt
echo 'Final order-280 row excluded.'
