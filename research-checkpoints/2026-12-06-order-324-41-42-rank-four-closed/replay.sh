#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for file in bases mod power directions; do c++ -O3 -std=c++20 "scripts/$file.cpp" -o "$tmp/$file"; done
"$tmp/bases" 324-41-42-r4 3 4 2>"$tmp/bases.summary" |
 "$tmp/mod" 204 120 1386 2>"$tmp/mod.summary" |
 "$tmp/power" 204 120 1386 2>"$tmp/power.summary" |
 "$tmp/directions" 204 120 1386 2>"$tmp/directions.summary" >"$tmp/types.txt"
cat "$tmp/bases.summary" "$tmp/mod.summary" "$tmp/power.summary" "$tmp/directions.summary" | diff -u certificates/basis.summary -
cat certificates/basis.summary
python3 -BS scripts/check.py "$tmp/types.txt"
