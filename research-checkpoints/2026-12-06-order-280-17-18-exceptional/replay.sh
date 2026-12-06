#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
c++ -std=c++17 -O3 scripts/roots.cpp -o "$t/roots"
"$t/roots" |diff - certificates/roots.txt
python3 -I scripts/exceptional.py certificates/roots.txt certificates/exceptional.jsonl |diff - certificates/exceptional.txt
python3 -I scripts/ordinary.py |diff - certificates/ordinary.txt
echo 'Order-280 208-high degree-17/18 row excluded.'
