#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
c++ -O3 -std=c++17 gram.cpp -o "$t/gram"
while read -r case; do
 case "$case" in
 231-18-20) count=2 ;;
 231-48-54|232-49-56) count=0 ;;
 234-36-37) count=6 ;;
 234-49-50) count=3 ;;
 esac
 "$t/gram" "$case" 2>"$t/gram.txt" | awk '{print NR-1,$0}' | python3 verify.py "$case" verify "certificates/$case.gz" | tee "$t/verify.txt"
 diff -u "certificates/$case.txt" "$t/gram.txt"
 grep -Eq "^bases=$count; exact exclusions=$count; residual=0; branch nodes=[0-9]+$" "$t/verify.txt"
done <certificates/cases.txt
