#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
python3 -I scripts/ordinary.py | diff - certificates/ordinary.txt
c++ -O3 -std=c++17 scripts/bounds.cpp -o "$t/bounds"
python3 -I scripts/incidences.py | "$t/bounds" | diff - certificates/twohost.txt
echo 'Order-256 degree-45/46 row excluded.'
