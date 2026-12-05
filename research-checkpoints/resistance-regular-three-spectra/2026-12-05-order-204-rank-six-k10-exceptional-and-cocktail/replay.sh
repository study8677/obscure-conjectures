#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
python3 scripts/cocktail.py >"$t/cocktail"
cmp certificates/COCKTAIL.json "$t/cocktail"
g++ -O3 -std=c++17 scripts/check.cpp -o "$t/check"
python3 scripts/input.py >"$t/input"
"$t/check" <"$t/input" >"$t/output"
cmp certificates/EXCEPTIONAL.txt "$t/output"
awk '$8!=0{exit 1} $1=="E8"&&$2==2&&$5==641&&$6==641{ok++} END{if(NR!=7||ok!=1)exit 1}' "$t/output"
echo 'All seven exceptional marked-root slice cases excluded.'
