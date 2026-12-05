#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
p="$(mktemp -d)"
trap 'rm -rf "$p"' EXIT
c++ -std=c++17 -O2 scripts/masks.cpp -o "$p/masks"
python3 scripts/slice.py | "$p/masks" > "$p/high" 2> "$p/out"
python3 scripts/populations.py < "$p/high" >> "$p/out"
diff -u certificates/POPULATIONS.txt "$p/out"
echo 'Order 216 final spectrum: four size-20 E7 types excluded'
