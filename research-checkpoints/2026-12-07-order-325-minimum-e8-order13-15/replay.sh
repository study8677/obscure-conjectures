#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
w="$(mktemp -d)"
trap 'rm -rf -- "$w"' EXIT
python3 scripts/fixture.py > "$w/fixture.txt"
c++ -std=c++17 -O3 scripts/orbits.cc -o "$w/orbits"
for n in 13 14 15; do
  "$w/orbits" "$((28-n))" < "$w/fixture.txt" > "$w/orbits$n.txt"
  cmp "$w/orbits$n.txt" "certificates/orbits$n.txt"
done
python3 scripts/check.py "$w"
