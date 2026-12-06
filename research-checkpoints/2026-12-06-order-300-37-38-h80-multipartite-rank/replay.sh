#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
c++ -std=c++17 -O3 scripts/classify.cpp -o "$t/classify"
"$t/classify" > "$t/certificate"
diff -u certificates/rank.txt "$t/certificate"
python3 -B scripts/verify.py certificates
cat "$t/certificate"
