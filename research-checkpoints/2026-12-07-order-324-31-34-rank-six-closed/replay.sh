#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
root=$PWD
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
c++ -std=c++17 -O2 scripts/collect.cpp -o "$tmp/collect"
for t in 0 18 17 16 15 14 13 12 11 10 9 8 7 6 5 4 3 2; do
  printf '%s : ' "$t"
  python3 -BS scripts/options.py 240 81 7 34 "$t" | "$tmp/collect" 240 81 7 2>&1
done | diff -u certificates/profiles.txt -
cd lean
lean --version | grep -F 'version 4.36.0'
lean -DwarningAsError=true OddClosingArithmetic.lean | diff -u "$root/certificates/lean.txt" -
