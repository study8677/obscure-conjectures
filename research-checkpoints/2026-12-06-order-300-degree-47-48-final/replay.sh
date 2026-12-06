#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
c++ -O3 -std=c++17 scripts/gram.cpp -o "$t/gram"
"$t/gram" 300-47-48-10-72 0 4 -100000 100000 -100000 100000 -100000 100000 2>"$t/roster" |
    awk 'NR==955 {print NR-1,$0}' >"$t/basis"
diff -u certificates/bases.txt "$t/roster"
diff -u certificates/basis954.txt "$t/basis"
python3 -B scripts/verify.py 300-47-48-10-72 "$t/basis" certificates/final-grid.jsonl.gz
