#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
c++ -O3 -std=c++20 scripts/graph_orbits.cpp -o "$tmp/orbits"
"$tmp/orbits" > "$tmp/graphs"
python3 scripts/screen.py "$tmp/graphs" certificates "$@"
