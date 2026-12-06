#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
c++ -O3 -std=c++17 scripts/gram.cpp -o "$t/gram"
for k in 240-27-28-6 240-43-46-2 240-44-45-2; do
 count=$(awk '{print $NF}' "certificates/$k.txt")
 "$t/gram" "$k" 2>"$t/gram.txt" | awk '{print NR-1,$0}' | python3 scripts/verify.py "$k" verify "certificates/$k.gz" | tee "$t/verify.txt"
 diff -u "certificates/$k.txt" "$t/gram.txt"
 grep -Eq "^bases=$count; exact exclusions=$count; residual=0; branch nodes=[0-9]+$" "$t/verify.txt"
done
python3 scripts/modes.py | diff - certificates/modes.txt
python3 scripts/regular15.py | diff - certificates/e7.txt
echo 'Five further order-240 spectra excluded.'
