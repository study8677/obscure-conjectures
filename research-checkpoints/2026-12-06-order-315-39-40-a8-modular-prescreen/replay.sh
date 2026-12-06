#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
c++ -O1 -std=c++17 scripts/gram.cpp -o "$tmp/gram"
c++ -O2 -std=c++17 scripts/filter.cpp -o "$tmp/filter"
"$tmp/gram" 315-39-40-a8 3 4 | "$tmp/filter" > "$tmp/survivors" 2> "$tmp/log"
cmp "$tmp/log" certificates/replay.txt
sha256sum "$tmp/survivors" | cut -d' ' -f1 > "$tmp/hash"
cmp "$tmp/hash" certificates/retained.sha256
cat "$tmp/log"
