#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
r=$(pwd);d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
mkdir "$d/q5" "$d/q19"
cd "$d/q5"
python3 -B "$r/scripts/q5/even_q9_fast.py" >even_q9_fast.raw
python3 -B "$r/scripts/q5/odd_q9_shapes.py" >odd_q9_shapes.raw
python3 -B "$r/scripts/q5/check_ordinary.py" "$r/certificates/q5-ordinary.jsonl.gz"
python3 -B "$r/scripts/q5/census.py" >exception.raw
grep '^m ' exception.raw >ex.out
python3 -B "$r/scripts/q5/check_exception.py" exception.raw "$r/certificates/q5-exception.jsonl" >>ex.out
diff -u "$r/certificates/q5-exception.txt" ex.out
cd "$d/q19"
c++ -std=c++17 -O3 "$r/scripts/q19/even_q18_fast.cpp" -o even
./even >even_q18_fast.raw
python3 -B "$r/scripts/q19/odd_q19_shapes_fast.py" >odd_q19_shapes_fast.raw
gzip -dc "$r/certificates/q19-ordinary.jsonl.gz" >ordinary.jsonl
python3 -B "$r/scripts/q19/check_small.py" 19 ordinary.jsonl >ordinary.out
diff -u "$r/certificates/q19-ordinary.txt" ordinary.out
python3 -B "$r/scripts/q19/exception-q19-b2.py" >exception.raw
python3 -B "$r/scripts/q19/check_exception_higher.py" exception.raw "$r/certificates/q19-exception.jsonl" >ex.out
diff -u "$r/certificates/q19-exception.txt" ex.out
cat ordinary.out ex.out
