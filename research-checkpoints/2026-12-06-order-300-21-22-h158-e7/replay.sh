#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
c++ -O3 -std=c++17 scripts/e7.cpp -o "$t/e7"
"$t/e7" >"$t/roster"
grep -v '^COMP ' "$t/roster" >"$t/census"
diff -u certificates/census.txt "$t/census"
grep "^COMP " "$t/roster" >"$t/bases"
cmp "$t/bases" certificates/bases.txt
python3 -B scripts/check.py "$t/roster" certificates/e7-dual.jsonl
