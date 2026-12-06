#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf -- "$t"' EXIT
c++ -O3 -std=c++17 scripts/gram.cpp -o "$t/gram"
k=300-34-37-2-232
"$t/gram" "$k" 0 4 -100000 100000 -100000 100000 -100000 100000 2>"$t/gram.txt" | awk '{print NR-1,$0}' | python3 scripts/verify.py "$k" verify certificates/moment-mod.gz |tee "$t/check"
diff -u certificates/bases.txt "$t/gram.txt"
grep -Eq '^bases=127; exact exclusions=127; residual=0; branch nodes=[0-9]+$' "$t/check"
echo 'Order-300 degree-34/37 spectrum excluded.'
