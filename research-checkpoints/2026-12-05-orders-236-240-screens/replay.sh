#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
for a in roots degrees; do
 c++ -O3 -std=c++17 "scripts/$a.cpp" -o "$t/$a"
 "$t/$a" 236 240 | LC_ALL=C sort > "$t/$a.txt"
 diff -u certificates/roster.txt "$t/$a.txt"
done
python3 scripts/check.py "$t/roots.txt" | diff - certificates/rank-one.txt
c++ -O3 -std=c++17 scripts/gram.cpp -o "$t/gram"
for k in 236-55-57 238-46-47 238-74-75; do
 case "$k" in
 236-55-57) count=3 ;;
 238-46-47) count=2 ;;
 238-74-75) count=0 ;;
 esac
 "$t/gram" "$k" 2>"$t/gram.txt" | awk '{print NR-1,$0}' | python3 scripts/verify.py "$k" verify "certificates/$k.gz" | tee "$t/verify.txt"
 diff -u "certificates/$k.txt" "$t/gram.txt"
 grep -Eq "^bases=$count; exact exclusions=$count; residual=0; branch nodes=[0-9]+$" "$t/verify.txt"
done
echo 'Orders 236–239 excluded; 34 spectra at 240 remain.'
