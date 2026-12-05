#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
c++ -O3 -std=c++17 gram.cpp -o "$t/gram"
for case in 228-23-26 228-68-70 228-34-35; do
 case "$case" in
 228-23-26) count=1 ;;
 228-68-70) count=0 ;;
 228-34-35) count=324 ;;
 esac
 "$t/gram" "$case" 2>"$t/gram.txt" | awk '{print NR-1,$0}' | python3 verify.py "$case" verify "certificates/$case.gz" | tee "$t/verify.txt"
 diff -u "certificates/$case.txt" "$t/gram.txt"
 grep -Eq "^bases=$count; exact exclusions=$count; residual=0; branch nodes=[0-9]+$" "$t/verify.txt"
done
python3 cut.py | tee "$t/cuts.txt"
diff -u certificates/cuts.txt "$t/cuts.txt"
grep -xc EXCLUDED "$t/cuts.txt" | grep -qx 3
