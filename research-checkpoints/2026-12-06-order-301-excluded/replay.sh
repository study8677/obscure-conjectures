#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
for s in roots degrees; do
  c++ -O3 -std=c++17 "scripts/$s.cpp" -o "$tmp/$s"
  "$tmp/$s" 301 301 | LC_ALL=C sort > "$tmp/$s.out"
done
LC_ALL=C sort certificates/spectrum.txt > "$tmp/expected"
cmp "$tmp/roots.out" "$tmp/degrees.out"
cmp "$tmp/roots.out" "$tmp/expected"
python3 scripts/check.py verify
