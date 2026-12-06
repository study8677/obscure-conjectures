#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
c++ -O1 -std=c++20 scripts/graph_orbits.cpp -o "$tmp/orbits"
"$tmp/orbits" > "$tmp/graphs.txt"
pids=()
for J in 24 25 26; do
  python3 scripts/finalscreen.py "$tmp/graphs.txt" "$J" > "$tmp/$J.txt" &
  pids+=("$!")
done
for pid in "${pids[@]}"; do wait "$pid"; done
cat "$tmp/24.txt" "$tmp/25.txt" "$tmp/26.txt" > "$tmp/result"
if [[ $# -gt 0 ]]; then cmp certificates/screens.txt "$tmp/result";fi
cat "$tmp/result"
