#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
{
 python3 -B scripts/check.py certificates
 python3 -B scripts/m11.py
 python3 -B scripts/middle.py
 python3 -B scripts/full7.py
 c++ -std=c++17 -O3 scripts/full.cpp -o "$t/full"
 "$t/full" | python3 -B scripts/full_gram.py
} > "$t/replay.txt"
diff -u certificates/replay.txt "$t/replay.txt"
cat "$t/replay.txt"
