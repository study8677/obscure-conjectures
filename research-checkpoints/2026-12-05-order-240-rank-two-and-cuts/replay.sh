#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
c++ -O3 -std=c++17 scripts/gram.cpp -o "$t/gram"
while read -r k; do
 count=$(awk '{print $NF}' "certificates/$k.txt")
 "$t/gram" "$k" 2>"$t/gram.txt" | awk '{ print NR-1,$0 }' | python3 scripts/verify.py "$k" verify "certificates/$k.gz" | tee "$t/verify.txt"
 diff -u "certificates/$k.txt" "$t/gram.txt"
 grep -Eq "^bases=$count; exact exclusions=$count; residual=0; branch nodes=[0-9]+$" "$t/verify.txt"
done <certificates/cases.txt
python3 scripts/cut.py | diff - certificates/cuts.txt
echo 'Fifteen rank-two spectra plus four further cut exclusions verified.'
