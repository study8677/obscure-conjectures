#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
c++ -O3 -std=c++17 scripts/gram.cpp -o "$t/gram"
for k in 242-36-42-2 242-41-42-7 242-45-46-11 242-73-75-6; do
 n=$(awk '{print $NF}' "certificates/$k.txt")
 "$t/gram" "$k" 2>"$t/gram.txt" | awk '{print NR-1,$0}' | python3 scripts/verify.py "$k" verify "certificates/$k.gz" | tee "$t/verify.txt"
 diff -u "certificates/$k.txt" "$t/gram.txt"
 grep -Eq "^bases=$n; exact exclusions=$n; residual=0; branch nodes=[0-9]+$" "$t/verify.txt"
done
python3 scripts/cut.py | diff - certificates/cuts.txt
echo 'All seven remaining order-242 spectra excluded.'
