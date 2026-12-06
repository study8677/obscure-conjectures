#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf -- "$t"' EXIT
c++ -O3 -std=c++17 scripts/roots.cpp -o "$t/roots"
"$t/roots" |diff - certificates/exceptional.txt
test "$(grep -c '^COMP ' certificates/exceptional.txt || true)" = 0
python3 scripts/parity.py |diff - certificates/parity.txt
python3 scripts/ordinary-bip-all.py |diff - certificates/ordinary.txt
echo 'Only ordinary line graphs of bipartite bases remain.'
