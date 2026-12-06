#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
c++ -std=c++17 -O3 scripts/roots.cpp -o "$t/roots"
c++ -std=c++17 -O3 scripts/degrees.cpp -o "$t/degrees"
"$t/roots" 324 325 > "$t/roots.txt" & a=$!
"$t/degrees" 324 325 > "$t/degrees.txt" & b=$!
wait "$a"
wait "$b"
LC_ALL=C sort "$t/roots.txt" > "$t/roots.sorted"
LC_ALL=C sort "$t/degrees.txt" > "$t/degrees.sorted"
diff -u "$t/roots.sorted" "$t/degrees.sorted"
diff -u <(LC_ALL=C sort certificates/roster.txt) "$t/roots.sorted"
python3 -BS scripts/rank_one.py "$t/roots.sorted" | diff -u certificates/rank_one.txt -
python3 -BS scripts/check.py | diff -u certificates/rank_two.txt -
tail -3 certificates/rank_two.txt
