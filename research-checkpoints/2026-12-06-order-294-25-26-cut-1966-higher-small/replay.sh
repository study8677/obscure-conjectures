#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
r=$(pwd)
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cd "$d"
c++ -std=c++17 -O3 "$r/scripts/even_q16.cpp" -o even
./even >even_q16_cpp.raw
python3 -B "$r/scripts/odd_q16_shapes_fast.py" >odd_q16_shapes_fast.raw
python3 -B "$r/scripts/population_maxima.py" >small-population-maxima.out
diff -u "$r/certificates/small-population-maxima.txt" small-population-maxima.out
for m in 12 13 16; do
 gzip -dc "$r/certificates/ordinary-q$m.jsonl.gz" > "ordinary-q$m.jsonl"
 python3 -B "$r/scripts/check_small_fast.py" "$m" "ordinary-q$m.jsonl" > "ordinary-q$m.out"
 diff -u "$r/certificates/ordinary-q$m.txt" "ordinary-q$m.out"
 cat "ordinary-q$m.out"
done
for m in 13 16; do
 python3 -B "$r/scripts/exception-q$m.py" > "exception-q$m.raw"
 proof=/dev/null
 [ "$m" -eq 13 ] || proof="$r/certificates/exception-q$m.jsonl"
 python3 -B "$r/scripts/check_exception_higher.py" "exception-q$m.raw" "$proof" > "exception-q$m.out"
 diff -u "$r/certificates/exception-q$m.txt" "exception-q$m.out"
 cat "exception-q$m.out"
done
