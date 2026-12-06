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
 c++ -O3 -std=c++17 "$r/scripts/cutfast.cpp" -o "$d/f"
 "$d/f" 1972 > "$d/hist"
 ledger=$d/hist
fi
test "$(sha256sum "$ledger" | cut -d' ' -f1)" = "$(cat "$r/certificates/hist.sha256")"
python3 -B "$r/scripts/census.py" > "$d/exception"
grep '^m ' "$d/exception" > "$d/exact"
python3 -B "$r/scripts/check_exception.py" "$d/exception" "$r/certificates/exception.jsonl" >> "$d/exact"
diff -u "$r/certificates/exception.txt" "$d/exact"
python3 -B "$r/scripts/even_q9_fast.py" > even_q9_fast.raw
python3 -B "$r/scripts/odd_q9_shapes.py" > odd_q9_shapes.raw
python3 -B "$r/scripts/check_ordinary.py" "$r/certificates/ordinary.jsonl.gz"
python3 -B "$r/scripts/cut1972_cap17extra.py" "$ledger" > "$d/count"
diff -u "$r/certificates/extra.txt" "$d/count"
tail -2 "$d/exact"
cat "$d/count"
