#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
c++ -O3 -std=c++17 scripts/gram.cpp -o "$t/gram"
"$t/gram" 300-27-28-6-24 0 4 -100000 100000 -100000 100000 -100000 100000 >"$t/raw" 2>"$t/summary"
diff -u certificates/h24.txt "$t/summary"
test "$(sha256sum "$t/raw" | cut -d ' ' -f 1)" = "$(cat certificates/h24.sha256)"
up=../2026-12-06-order-300-27-28-h24-rank4-screen
if [ -f "$up/certificates/exact.txt" ]; then cmp "$up/certificates/exact.txt" certificates/previous.txt; fi
python3 -B scripts/verify.py 300-27-28-6-24 certificates <"$t/raw" >"$t/exact"
diff -u certificates/exact.txt "$t/exact"
head -2 "$t/exact"
