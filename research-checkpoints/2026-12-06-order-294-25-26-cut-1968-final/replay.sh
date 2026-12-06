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
python3 -B "$r/scripts/check_ordinary.py" "$r/certificates/ordinary.jsonl.gz" "$r/certificates/core.jsonl"
python3 -B "$r/scripts/exception_q10_q12_b21_h19.py" > "$d/exception"
grep '^m ' "$d/exception" > "$d/result"
python3 -B "$r/scripts/check_exception.py" "$d/exception" "$r/certificates/exception.jsonl" >> "$d/result"
diff -u "$r/certificates/exception.txt" "$d/result"
tail -2 "$d/result"
python3 -B "$r/scripts/check_ledger.py" "$ledger" "$r/certificates/residual.sha256"
