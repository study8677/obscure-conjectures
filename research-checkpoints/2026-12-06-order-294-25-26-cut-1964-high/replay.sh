#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
r=$(pwd);d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cd "$d"
c++ -std=c++17 -O3 "$r/scripts/even_q18_fast.cpp" -o even
./even >even_q18_fast.raw
python3 -B "$r/scripts/odd_q18_shapes_fast.py" >odd_q18_shapes_fast2.raw
gzip -dc "$r/certificates/ordinary-q18.jsonl.gz" >ordinary-q18.jsonl
python3 -B "$r/scripts/check_small.py" 18 ordinary-q18.jsonl >ordinary.out
diff -u "$r/certificates/ordinary-q18.txt" ordinary.out
python3 -B "$r/scripts/core_verify18.py" 18 "$r/certificates/core-q18.jsonl"
python3 -B "$r/scripts/exception-wide-q18.py" >ex.raw
python3 -B "$r/scripts/check_exception_higher.py" ex.raw "$r/certificates/exception-q18.jsonl" >exception.out
diff -u "$r/certificates/exception-q18.txt" exception.out
python3 -B "$r/scripts/exceptional_ranks1962.py" ex.raw >ranks.out
diff -u "$r/certificates/exception-ranks.txt" ranks.out
cat ordinary.out exception.out ranks.out
