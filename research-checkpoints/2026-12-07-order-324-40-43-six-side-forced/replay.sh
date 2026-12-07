#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
root=$PWD
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
python3 -BS scripts/options.py > "$tmp/options"
c++ -std=c++17 -O2 scripts/classify.cpp -o "$tmp/classify"
"$tmp/classify" < "$tmp/options" | diff -u certificates/packings.txt -
python3 -BS scripts/close.py "$tmp/options" | diff -u certificates/close.txt -
cd lean
lean --version | grep -F 'version 4.36.0'
lean -DwarningAsError=true SixForcedArithmetic.lean | diff -u "$root/certificates/lean.txt" -
