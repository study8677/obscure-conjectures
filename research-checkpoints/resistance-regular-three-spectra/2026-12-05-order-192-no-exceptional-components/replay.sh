#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT
python3 scripts/replay.py --matrix > "$t/matrix"
g++ -O3 -std=c++17 scripts/masks.cpp -o "$t/masks"
"$t/masks" < "$t/matrix" > "$t/list"
python3 scripts/replay.py "$t/list"
python3 scripts/e8_pairs.py
