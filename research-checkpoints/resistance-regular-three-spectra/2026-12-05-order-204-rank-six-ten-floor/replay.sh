#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t=$(mktemp -d);trap 'rm -rf "$t"' EXIT
python3 scripts/line.py
g++ -O3 -std=c++17 scripts/check.cpp -o "$t/check"
python3 scripts/input.py | "$t/check" > "$t/results"
cmp "$t/results" certificates/EXCEPTIONAL.txt
awk 'BEGIN{n=0;bad=0}{n++;bad+=$8}END{if(n!=6||bad!=0)exit 1}' "$t/results"
echo 'All exceptional eight-low-neighbor configurations excluded'
