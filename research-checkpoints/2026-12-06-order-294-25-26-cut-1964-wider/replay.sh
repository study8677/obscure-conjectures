#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
r=$(pwd); d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cd "$d"
c++ -O3 -std=c++17 "$r/scripts/q13/even_q16.cpp" -o even
./even > even_q16_cpp.raw
python3 -B "$r/scripts/q13/odd_q16_shapes_fast.py" >odd_q16_shapes_fast.raw
gzip -dc "$r/certificates/q13-ordinary.jsonl.gz" > ordinary13.jsonl
python3 -B "$r/scripts/q13/check_small.py" 13 ordinary13.jsonl >ordinary13.out
diff -u "$r/certificates/q13-ordinary.txt" ordinary13.out
python3 -B "$r/scripts/q13/check_core.py" 13 "$r/certificates/q13-core.jsonl"
python3 -B "$r/scripts/q13/exception-wide-q13.py" >exception13.raw
python3 -B "$r/scripts/q13/check_exception_higher.py" exception13.raw /dev/null >exception13.out
diff -u "$r/certificates/q13-exception.txt" exception13.out
python3 -B "$r/scripts/q0/check_small.py" "$r/certificates/q0-ordinary.jsonl"
python3 -B "$r/scripts/q0/census.py" >exception0.raw
grep '^m ' exception0.raw >exception0.out
python3 -B "$r/scripts/q0/check_exception.py" exception0.raw "$r/certificates/q0-exception.jsonl" >>exception0.out
diff -u "$r/certificates/q0-exception.txt" exception0.out
ledger=${1:-"$r/../2026-12-06-order-294-25-26-cut-1964-transport/certificates/exact.txt.gz"}
python3 -B "$r/scripts/scope.py" "$ledger" "$r/certificates/residual.sha256" >scope.out
diff -u "$r/certificates/scope.txt" scope.out
cat scope.out
