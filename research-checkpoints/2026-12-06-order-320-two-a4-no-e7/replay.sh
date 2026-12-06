#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
src=$PWD
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
export PYTHONDONTWRITEBYTECODE=1
c++ -O3 -std=c++17 scripts/emit.cpp -o "$t/emit"
c++ -O3 -std=c++17 scripts/capacity.cpp -o "$t/capacity"
python3 scripts/gen.py 8 > "$t/in"
"$t/emit" < "$t/in" | sed -n 's/^MASK //p' > "$t/minuscule-masks.txt"
python3 scripts/lowdata.py > "$t/lowdata.txt"
(
 cd "$t"
 echo 'degree 38: size tested degree-fail pair-fail survivors'
 ./capacity 38 30 26 emit > survive38.txt
 echo 'degree 46: size tested degree-fail pair-fail survivors'
 ./capacity 46 38 34 emit > survive46.txt
 test ! -s survive46.txt
 python3 "$src/scripts/saturation.py" survive38.txt
) > "$t/out" 2>&1
if [[ $# -eq 0 ]]; then cmp certificates/replay.txt "$t/out"; fi
cat "$t/out"
