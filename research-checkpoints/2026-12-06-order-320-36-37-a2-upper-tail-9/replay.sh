#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
c++ -O3 -std=c++17 scripts/gram.cpp -o "$t/gram"
c++ -O3 -std=c++17 scripts/filter.cpp -o "$t/filter"
for v in 9 10 11 12; do
  printf 'first %s\n' "$v"
  "$t/gram" 320-36-37-a2-H290 0 0 "$v" "$v" 2> "$t/g" | "$t/filter" 36 37 2 32 40 290 > "$t/ret" 2> "$t/f"
  test ! -s "$t/ret"
  cat "$t/g" "$t/f"
done >"$t/report"
cmp certificates/replay.txt "$t/report"
cat "$t/report"
