#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
c++ -O3 -std=c++17 scripts/cutfast.cpp -o "$d/cut"
"$d/cut" 1974 > "$d/out" 2> "$d/summary"
diff -u certificates/screen.txt "$d/summary"
test "$(sha256sum "$d/out" | cut -d' ' -f1)" = "$(cat certificates/hist.sha256)"
python3 -B scripts/check_k73.py certificates/k73.json
python3 -B scripts/cut1974_struct.py "$d/out" > "$d/struct"
diff -u certificates/struct.txt "$d/struct"
cat "$d/summary" "$d/struct"
