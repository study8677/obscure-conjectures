#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
r=$(pwd);d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cd "$d"
python3 -B "$r/scripts/check_small.py" "$r/certificates/small.jsonl"
python3 -B "$r/scripts/census.py" >exception.raw
grep '^m ' exception.raw >ex.out
python3 -B "$r/scripts/check_exception.py" exception.raw "$r/certificates/exception.jsonl" >>ex.out
diff -u "$r/certificates/exception.txt" ex.out
tail -2 ex.out
