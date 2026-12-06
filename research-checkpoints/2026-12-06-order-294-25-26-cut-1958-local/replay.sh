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
cp odd_q18_shapes_fast2.raw odd_q19_shapes_fast.raw
for m in 14 21;do
 gzip -dc "$r/certificates/ordinary$m.jsonl.gz" >ordinary.jsonl
 python3 -B "$r/scripts/check_small.py" "$m" ordinary.jsonl >ordinary.out
 diff -u "$r/certificates/ordinary$m.txt" ordinary.out
 cat ordinary.out
done
python3 -B "$r/scripts/check_core14.py" 14 "$r/certificates/core14.jsonl"
python3 -B "$r/scripts/exception-q21.py" >exception.raw
python3 -B "$r/scripts/check_exception_higher.py" exception.raw "$r/certificates/exception21.jsonl" >ex.out
diff -u "$r/certificates/exception21.txt" ex.out
cat ex.out
