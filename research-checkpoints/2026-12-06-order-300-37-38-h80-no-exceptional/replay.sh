#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
${CXX:-c++} -std=c++17 -O3 scripts/e7.cpp -o "$tmp/e7"
"$tmp/e7" > "$tmp/census.txt"
diff -u certificates/e7.raw "$tmp/census.txt"
python3 -B scripts/verify.py "$tmp/census.txt" certificates/farkas.jsonl
