#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
for x in ordinary attachment; do python3 -I "scripts/$x.py" | diff - "certificates/$x.txt"; done
c++ -std=c++17 -O3 scripts/exceptional.cpp -o "$t/exceptional"
"$t/exceptional" | diff - certificates/exceptional.txt
echo 'Final order-250 row excluded.'
