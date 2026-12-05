#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t=$(mktemp -d);trap 'rm -r -- "$t"' EXIT
g++ -O3 -std=c++17 scripts/check.cpp -o "$t/check"
python3 scripts/line.py
python3 scripts/input.py 20 |"$t/check" 20 147 161 >"$t/K1"
python3 scripts/input.py 18 |"$t/check" 18 118 160 >"$t/K3"
for k in 1 3;do
 cmp "$t/K$k" "certificates/K$k.txt"
 awk '{n+=$5}END{if(NR!=2||n!=0)exit 1}' "$t/K$k"
done
echo "Exact exceptional marked cases excluded"
