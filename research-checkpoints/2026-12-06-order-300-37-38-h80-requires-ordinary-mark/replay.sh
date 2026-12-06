#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
${CXX:-c++} -std=c++17 -O3 scripts/classify.cpp -o "$t/classify"
"$t/classify" >"$t/recomputed"
diff -u certificates/exact.txt "$t/recomputed"
python3 -B scripts/independent.py "$t/recomputed"
cat "$t/recomputed"
