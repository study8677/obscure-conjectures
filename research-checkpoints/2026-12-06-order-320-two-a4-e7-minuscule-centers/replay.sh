#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
export PYTHONDONTWRITEBYTECODE=1
c++ -O3 -std=c++17 scripts/census.cpp -o "$t/census"
python3 scripts/gen.py 8 > "$t/in"
"$t/census" < "$t/in" > "$t/out"
cmp certificates/replay.txt "$t/out"
cat "$t/out"
