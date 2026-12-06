#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
c++ -O3 -std=c++17 scripts/roots.cpp -o "$t/roots"
"$t/roots" |diff - certificates/roots.txt
test "$(grep -c '^COMP' certificates/roots.txt || true)" = 0
python3 -I scripts/ordinary.py |diff - certificates/ordinary.txt
echo 'Both degree-12/13 spectra at order 270 excluded.'
