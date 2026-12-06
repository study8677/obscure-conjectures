#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
export PYTHONDONTWRITEBYTECODE=1
c++ -O3 -std=c++17 scripts/census.cpp -o "$t/census"
{
 python3 scripts/gen.py 6 | "$t/census"
 python3 scripts/check.py
} > "$t/out"
if [[ $# -eq 0 ]]; then cmp certificates/replay.txt "$t/out"; fi
cat "$t/out"
