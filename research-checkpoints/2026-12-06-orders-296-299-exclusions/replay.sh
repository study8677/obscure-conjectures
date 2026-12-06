#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
python3 -I scripts/cut.py |diff - certificates/cuts.txt
test "$(grep -c '^EXCLUDED$' certificates/cuts.txt)" = 3
c++ -O3 -std=c++17 scripts/gram.cpp -o "$t/gram"
k=296-80-81-4-210
"$t/gram" "$k" 0 4 -100000 100000 -100000 100000 -100000 100000 2>"$t/gram.txt" | awk '{print NR-1,$0}' | python3 scripts/verify.py "$k" verify certificates/moments.gz | tee "$t/check"
diff -u certificates/gram.txt "$t/gram.txt"
grep -Eq '^bases=14; exact exclusions=14; residual=0; branch nodes=[0-9]+$' "$t/check"
echo 'Orders 296 and 299 excluded.'
