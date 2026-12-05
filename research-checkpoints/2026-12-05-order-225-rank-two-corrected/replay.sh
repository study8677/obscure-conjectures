#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
c++ -O3 -std=c++17 gram.cpp -o "$t/gram"
for case in r2-39-42 r2-40-42 r2-42-43; do
 case "$case" in
 r2-39-42) count=6 ;;
 r2-40-42) count=12 ;;
 r2-42-43) count=2 ;;
 esac
 "$t/gram" "$case" 2>"$t/gram.txt" | awk '{print NR-1,$0}' | python3 verify.py "$case" verify "certificates/$case.gz" | tee "$t/verify.txt"
 diff -u "certificates/$case.txt" "$t/gram.txt"
 grep -Eq "^bases=$count; exact exclusions=$count; residual=0; branch nodes=[0-9]+$" "$t/verify.txt"
done
