#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t=$(mktemp -d);trap 'rm -r -- "$t"' EXIT
bash ../2026-12-05-order-207-root-one-neighbor-floor/replay.sh
python3 scripts/line.py
for k in 5 7;do
 g++ -O3 -std=c++17 "scripts/k$k-check.cpp" -o "$t/check"
 python3 "scripts/k$k-input.py" |"$t/check" >"$t/K$k"
 cmp "$t/K$k" "certificates/K$k.txt"
 awk '{n+=$8}END{if(n!=0)exit 1}' "$t/K$k"
done
echo 'No exceptional configurations; order-207 root-one spectrum excluded'
