#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
r=$(pwd)
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
case ${1-} in /*) ledger=$1;; ?*) ledger=$r/$1;; esac
if [ -z "${ledger-}" ]; then
  c++ -O3 -std=c++17 scripts/cutfast.cpp -o "$d/filter"
  "$d/filter" 1972 > "$d/hist" 2> "$d/screen"
  diff -u certificates/screen.txt "$d/screen"
  ledger=$d/hist
fi
test "$(sha256sum "$ledger" | cut -d' ' -f1)" = "$(cat certificates/hist.sha256)"
python3 -B scripts/check.py certificates/k73.json certificates/leaf.jsonl
python3 -B scripts/cut1972_struct.py "$ledger" > "$d/scope"
diff -u certificates/scope.txt "$d/scope"
cat certificates/screen.txt "$d/scope"
