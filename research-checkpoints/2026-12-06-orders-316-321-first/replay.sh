#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
for s in roots degrees; do
  c++ -O3 -std=c++17 "scripts/$s.cpp" -o "$tmp/$s"
  "$tmp/$s" 316 321 | LC_ALL=C sort > "$tmp/$s.out"
done
cmp "$tmp/roots.out" "$tmp/degrees.out"
cmp "$tmp/roots.out" certificates/spectral-roster.txt
python3 scripts/check.py "$tmp/roots.out" > "$tmp/rank-one"
cmp "$tmp/rank-one" certificates/rank-one.txt
export PYTHONDONTWRITEBYTECODE=1
python3 scripts/check319.py > "$tmp/order319"
cmp "$tmp/order319" certificates/order319-cut.txt
tail -n1 "$tmp/rank-one"
