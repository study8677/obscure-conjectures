#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t=$(mktemp -d);trap 'rm -r -- "$t"' EXIT
python3 scripts/line.py
for k in k0 k2 k4 k4-low;do
 g++ -O3 -std=c++17 "scripts/$k-check.cpp" -o "$t/check"
 python3 "scripts/$k-input.py" | "$t/check" > "$t/results"
 cmp "$t/results" "certificates/$k.txt"
done
awk 'END{if(NR!=1||$6!=0)exit 1}' certificates/k0.txt
awk '{n+=$7}END{if(NR!=2||n!=0)exit 1}' certificates/k2.txt
grep -Fx '59040 19 0' certificates/k4-low.txt
echo 'Exact exceptional marked-neighborhood exclusions verified'
