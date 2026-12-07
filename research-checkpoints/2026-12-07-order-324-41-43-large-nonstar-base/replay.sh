#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
root=$PWD
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
python3 -BS scripts/options.py > "$tmp/options"
c++ -std=c++17 -O2 scripts/classify.cpp -o "$tmp/classify"
"$tmp/classify" < "$tmp/options" 2>&1 | diff -u certificates/packings.txt -
python3 -BS scripts/arithmetic.py | diff -u certificates/arithmetic.txt -
cd lean
lean --version | grep -F 'version 4.36.0'
lean -DwarningAsError=true NonstarArithmetic.lean | diff -u "$root/certificates/lean.txt" -
