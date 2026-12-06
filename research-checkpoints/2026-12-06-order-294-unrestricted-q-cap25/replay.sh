#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
r=$(pwd);d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cd "$d"
python3 -B "$r/scripts/odd_count_bound.py"
c++ -std=c++17 -O3 "$r/scripts/even_q18_fast.cpp" -o even
./even >even_q18_fast.raw
python3 -B "$r/scripts/odd_q18_shapes_fast.py" >odd_q18_shapes_fast2.raw
gzip -dc "$r/certificates/ordinary.jsonl.gz" >ordinary.jsonl
python3 -B "$r/scripts/check_small.py" 25 ordinary.jsonl >ordinary.out
python3 -B "$r/scripts/check_core.py" 18 "$r/certificates/core.jsonl"
python3 -B "$r/scripts/exception-universal.py" >exception.raw
python3 -B "$r/scripts/check_exception.py" exception.raw "$r/certificates/exception.jsonl" >ex.out
diff -u "$r/certificates/ordinary.txt" ordinary.out
diff -u "$r/certificates/exception.txt" ex.out
cat ordinary.out ex.out
