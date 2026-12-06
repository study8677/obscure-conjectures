#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
c++ -O3 -std=c++17 scripts/gram.cpp -o "$t/gram"
k=284-64-68-2-255
"$t/gram" "$k" 0 4 -100000 100000 -100000 100000 -100000 100000 2>"$t/gram.txt" | awk '{print NR-1,$0}' | python3 scripts/verify.py "$k" verify certificates/moments.gz | tee "$t/check"
diff -u certificates/bases.txt "$t/gram.txt"
grep -Eq '^bases=8; exact exclusions=8; residual=0; branch nodes=[0-9]+$' "$t/check"
