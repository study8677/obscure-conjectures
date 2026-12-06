#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
for script in ordinary twohost; do
 python3 -I "scripts/$script.py" | diff - "certificates/$script.txt"
done
c++ -O3 -std=c++17 scripts/roots.cpp -o "$t/roots"
"$t/roots" | diff - certificates/roots.txt
python3 -I scripts/exceptional.py certificates/exceptional.jsonl | diff - certificates/exceptional.txt
echo 'Order-256 row with 192 highs excluded.'
