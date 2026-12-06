#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
r=$(pwd)
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
case ${1-} in /*) ledger=$1;; ?*) ledger=$r/$1;; esac
cd "$d"
if [ -z "${ledger-}" ]; then
  c++ -O3 -std=c++17 "$r/scripts/cutfast.cpp" -o "$d/filter"
  "$d/filter" 1974 > "$d/hist"
  ledger=$d/hist
fi
test "$(sha256sum "$ledger" | cut -d' ' -f1)" = "$(cat "$r/certificates/hist.sha256")"
python3 -B "$r/scripts/even_q9_fast.py" > even_q9_fast.raw
python3 -B "$r/scripts/odd_q9_shapes.py" > odd_q9_shapes.raw
python3 -B "$r/scripts/check.py" "$r/certificates/small.jsonl.gz"
python3 -B "$r/scripts/scope.py" "$ledger" > "$d/stats"
diff -u "$r/certificates/scope.txt" "$d/stats"
cat "$d/stats"
