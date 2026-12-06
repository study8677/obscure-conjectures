#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for file in bases mod power directions; do c++ -O3 -std=c++20 "scripts/$file.cpp" -o "$tmp/$file"; done
for k in 3 4; do
 for i in {0..5}; do
  f="$tmp/$k-$i"; lb=$((-94+36*i)); ub=$((lb+35))
  "$tmp/bases" 324-46-47-r4 "$k" "$k" "$lb" "$ub" 2>"$f.bases" |
   "$tmp/mod" 224 100 9720 2>"$f.mod" |
   "$tmp/power" 224 100 9720 2>"$f.power" |
   "$tmp/directions" 224 100 9720 2>"$f.directions" >"$f.types"
  printf '%s\n' "chunk $k-$i"
  cat "$f.bases" "$f.mod" "$f.power" "$f.directions"
 done
done >"$tmp/baseline"
diff -u certificates/basis.summary "$tmp/baseline"
cat "$tmp"/[34]-?.types >"$tmp/types.txt"
python3 -BS scripts/check.py "$tmp/types.txt"
