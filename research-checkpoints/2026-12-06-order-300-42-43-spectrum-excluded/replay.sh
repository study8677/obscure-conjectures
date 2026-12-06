#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
{
 python3 -B scripts/check.py
 python3 -B scripts/middle.py
 c++ -std=c++17 -O3 scripts/full.cpp -o "$t/full"
 "$t/full" > "$t/full.log"
 python3 -B scripts/verify_full.py < "$t/full.log"
} > "$t/replay.txt"
diff -u certificates/replay.txt "$t/replay.txt"
cat "$t/replay.txt"
