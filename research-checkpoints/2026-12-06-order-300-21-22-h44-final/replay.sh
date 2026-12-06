#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
c++ -O3 -std=c++17 scripts/gram.cpp -o "$t/gram"
"$t/gram" 300-21-22-5-44 0 4 -100000 100000 -100000 100000 -100000 100000 >"$t/raw" 2>"$t/summary"
diff -u certificates/h44.txt "$t/summary"
test "$(sha256sum "$t/raw" | cut -d' ' -f1)" = "$(cat certificates/h44.sha256)"
python3 -B scripts/verify.py 300-21-22-5-44 certificates/dual.jsonl.gz <"$t/raw"
