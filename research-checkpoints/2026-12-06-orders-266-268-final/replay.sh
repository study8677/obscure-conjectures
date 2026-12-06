#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
c++ -O3 -std=c++17 scripts/gram.cpp -o "$t/gram"
while read -r k; do
 n=$(awk '{print $NF}' "certificates/$k.txt")
 "$t/gram" "$k" 0 4 -100000 100000 -100000 100000 -100000 100000 2>"$t/gram.txt" | awk '{print NR-1,$0}' | python3 scripts/verify.py "$k" verify "certificates/$k.gz" | tee "$t/verify.txt"
 diff -u "certificates/$k.txt" "$t/gram.txt"
 grep -Eq "^bases=$n; exact exclusions=$n; residual=0; branch nodes=[0-9]+$" "$t/verify.txt"
done <certificates/keys.txt
python3 -I scripts/ordinary.py |diff - certificates/ordinary.txt
c++ -O3 -std=c++17 scripts/bounds.cpp -o "$t/bounds"
python3 -I scripts/incidences.py |"$t/bounds" |diff - certificates/bounds.txt
test "$(awk '$NF!=0 {n++} END {print n+0}' certificates/bounds.txt)" = 0
echo 'Final candidates at orders 266 and 268 excluded.'
