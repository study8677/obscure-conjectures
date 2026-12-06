#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
c++ -O3 -std=c++17 scripts/simplex.cpp -o "$t/simplex"
"$t/simplex" > "$t/roster" 2> "$t/counts"
cmp certificates/simplex-roster.txt "$t/roster"
{ cat "$t/counts"; python3 scripts/check.py "$t/roster"; } > "$t/result"
if [[ $# -eq 0 ]]; then cmp certificates/replay.txt "$t/result"; fi
cat "$t/result"
