#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for file in bases mod power directions; do c++ -O3 -std=c++20 "scripts/$file.cpp" -o "$tmp/$file"; done
for item in 31-34 32-33; do
  if [[ "$item" == 31-34 ]]; then l=260; h=64; else l=240; h=84; fi
  "$tmp/bases" "324-$item-r4" 3 4 2>"$tmp/bases.summary" |
    "$tmp/mod" "$l" "$h" 792 2>"$tmp/mod.summary" |
    "$tmp/power" "$l" "$h" 792 2>"$tmp/power.summary" |
    "$tmp/directions" "$l" "$h" 792 2>"$tmp/directions.summary" >"$tmp/types.txt"
  cat "$tmp/bases.summary" "$tmp/mod.summary" "$tmp/power.summary" "$tmp/directions.summary" | diff -u "certificates/$item.summary" -
  cat "certificates/$item.summary"
  python3 -BS scripts/check.py "$item" "$tmp/types.txt"
done
