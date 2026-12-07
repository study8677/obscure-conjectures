#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
root=$PWD
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
c++ -std=c++17 -O2 scripts/collect.cpp -o "$tmp/collect"
for t in 10 9 8 7 6 5 4 3 2; do
  python3 -BS scripts/options.py "$t" | "$tmp/collect" "$t"
done | diff -u certificates/profiles.txt -
cd lean
lean --version | grep -F 'version 4.36.0'
lean -DwarningAsError=true R6ClosingArithmetic.lean | diff -u "$root/certificates/lean.txt" -
