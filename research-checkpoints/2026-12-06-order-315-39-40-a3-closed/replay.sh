#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf -- "$t"' EXIT
python3 scripts/arithmetic.py
c++ -O2 -std=c++20 scripts/orbit.cpp -o "$t/orbit"
c++ -O3 -std=c++20 scripts/canon.cpp -o "$t/canon"
"$t/orbit" > "$t/small"
ps=()
for f in 8 9 10 11 12; do
  ("$t/canon" "$f" | sort -u | python3 scripts/quotient.py > "$t/$f") &
  ps+=("$!")
done
for pid in "${ps[@]}"; do wait "$pid"; done
python3 scripts/screen.py "$t/small" "$t/8" "$t/9" "$t/10" "$t/11" "$t/12" > "$t/replay"
cmp certificates/replay.txt "$t/replay"
tail -11 "$t/replay"
