#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 PYTHONOPTIMIZE=0
python3 -I light/check.py | diff - light/arithmetic.txt
python3 -I structure.py | diff - certificates/structure.txt
tmp=$(mktemp -d);trap 'rm -rf "$tmp"' EXIT
cp e7/*.py e7/*.cpp e7/*.txt e7/*.out e7/*.json "$tmp/"
cd "$tmp"
python3 roots.py >roots.txt
python3 directions.py 12 16 <roots.txt >directions.txt
python3 centers.py <roots.txt >centers.txt
python3 profiles.py <roots.txt >profiles.txt
c++ -std=c++17 -O2 sweep.cpp -o sweep
./sweep roots.txt centers.txt profiles.txt <directions.txt >census.txt 2>sweep.log
grep '^TYPE' census.txt | diff - e7-types.txt
python3 small_orbits.py | diff - orbits.out
python3 e7_lp.py orbits-witnesses.json >verified.txt
test "$(grep -c 'EXCLUDED' verified.txt)" -eq 4
cat verified.txt
