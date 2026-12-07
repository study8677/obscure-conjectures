#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
root=$PWD
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
python3 -BS scripts/options.py > "$tmp/options"
c++ -std=c++17 -O2 scripts/collect.cpp -o "$tmp/collect"
"$tmp/collect" < "$tmp/options" > "$tmp/profiles"
python3 -BS scripts/screen.py "$tmp/profiles" | diff -u certificates/screen.txt -
cd lean
lean --version | grep -F 'version 4.36.0'
lean -DwarningAsError=true WeightArithmetic.lean | diff -u "$root/certificates/lean.txt" -
