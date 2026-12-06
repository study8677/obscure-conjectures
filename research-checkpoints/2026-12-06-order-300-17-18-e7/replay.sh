#!/bin/sh
set -eu
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
c++ -O3 -std=c++17 scripts/e7.cpp -o "$t/e7"
"$t/e7" >"$t/roster"
diff -u certificates/e7.txt "$t/roster"
if grep -q '^COMP ' "$t/roster"; then exit 1; fi
cat "$t/roster"
