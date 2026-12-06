#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
for a in roots degrees; do
 c++ -O3 -std=c++17 "scripts/$a.cpp" -o "$t/$a"
 "$t/$a" 241 245 | LC_ALL=C sort > "$t/$a.txt"
 diff -u certificates/roster.txt "$t/$a.txt"
done
python3 scripts/check.py "$t/roots.txt" | diff - certificates/rank-one.txt
tail -1 certificates/rank-one.txt
