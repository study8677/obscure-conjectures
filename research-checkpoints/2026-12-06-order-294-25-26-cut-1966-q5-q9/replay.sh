#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
r=$(pwd)
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cd "$d"
python3 -B "$r/scripts/census.py" > "$d/exception"
grep '^m ' "$d/exception" > "$d/exact"
python3 -B "$r/scripts/check_exception.py" "$d/exception" "$r/certificates/exception.jsonl" >> "$d/exact"
diff -u "$r/certificates/exception.txt" "$d/exact"
python3 -B "$r/scripts/even_q9_fast.py" > even_q9_fast.raw
python3 -B "$r/scripts/odd_q9_shapes.py" > odd_q9_shapes.raw
python3 -B "$r/scripts/check_ordinary.py" "$r/certificates/ordinary.jsonl.gz"
tail -2 "$d/exact"
