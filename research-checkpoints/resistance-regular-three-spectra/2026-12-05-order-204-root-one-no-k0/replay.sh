#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t=$(mktemp -d);trap 'rm -r -- "$t"' EXIT
g++ -O3 -std=c++17 scripts/check.cpp -o "$t/check"
python3 scripts/line.py
python3 scripts/slices.py | "$t/check" > "$t/results"
cmp "$t/results" certificates/EXCEPTIONAL.txt
awk 'BEGIN{n=0;bad=0}{n++;bad+=$6}END{if(n!=7||bad!=0)exit 1}' "$t/results"
echo "exceptional root-slice cases: no admissible marked neighborhood"
