#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
for f in roots bounds; do c++ -std=c++17 -O3 "scripts/$f.cpp" -o "$t/$f"; done
"$t/roots" |diff - certificates/roots.txt
python3 -I scripts/exceptional.py certificates/roots.txt certificates/exceptional.jsonl |diff - certificates/exceptional.txt
python3 -I scripts/ordinary.py |diff - certificates/ordinary.txt
python3 -I scripts/incidences.py | "$t/bounds" |diff - certificates/bounds.txt
python3 -I scripts/local.py certificates/bounds.txt |diff - certificates/local.txt
echo 'Final order-256 candidate excluded.'
