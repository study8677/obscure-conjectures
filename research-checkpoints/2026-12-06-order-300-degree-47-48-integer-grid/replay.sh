#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf -- "$t"' EXIT
c++ -O3 -std=c++17 scripts/gram.cpp -o "$t/gram"
k=300-47-48-10-72
cat certificates/grid.*.gz >"$t/grid.gz"
"$t/gram" "$k" 0 4 -100000 100000 -100000 100000 -100000 100000 2>"$t/gram.txt" | awk '{print NR-1,$0}' | python3 scripts/verify.py "$k" verify "$t/grid.gz" |tee "$t/check"
diff -u certificates/bases.txt "$t/gram.txt"
grep -Eq '^bases=1061; exact exclusions=1060; residual=1; branch nodes=[0-9]+$' "$t/check"
echo 'Basis 954 remains.'
