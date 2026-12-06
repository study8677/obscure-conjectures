#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
r=$(pwd)
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
case ${1-} in
 /*) ledger=$1;;
 ?*) ledger=$r/$1;;
 *) ledger=$r/certificates/residual.txt.gz;;
esac
cd "$d"
c++ -O3 -std=c++17 "$r/scripts/even_q12.cpp" -o "$d/even"
"$d/even" > even_q12_cpp.raw 2> "$d/even.count"
diff -u "$r/certificates/even.count" "$d/even.count"
python3 -B "$r/scripts/odd_q14_shapes.py" > odd_q14_shapes.raw
python3 -B "$r/scripts/exception_q10_b17_cap19.py" > "$d/E"
grep '^m ' "$d/E" > "$d/E.summary"
diff -u "$r/certificates/exception.txt" "$d/E.summary"
python3 -B "$r/scripts/check.py" "$r/certificates/ordinary.jsonl.gz" "$r/certificates/core.jsonl" "$d/E" "$ledger" "$r/certificates/residual.sha256"
