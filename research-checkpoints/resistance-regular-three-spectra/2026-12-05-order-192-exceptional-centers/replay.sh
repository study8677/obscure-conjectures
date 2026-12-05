#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT
python3 scripts/fixtures.py --matrices > "$t/matrices"
g++ -std=c++17 -O3 scripts/core.cpp -o "$t/core"
"$t/core" < "$t/matrices" > "$t/core.txt"
cmp certificates/core.txt "$t/core.txt"
python3 scripts/fixtures.py "$t/core.txt"
python3 scripts/fixtures_e67.py > "$t/e67"
"$t/core" < "$t/e67" > "$t/e67.txt"
cmp certificates/e67-core.txt "$t/e67.txt"
python3 scripts/zero_low.py
