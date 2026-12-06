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
python3 -B "$r/scripts/census.py" > "$d/census"
grep '^m ' "$d/census" > "$d/out"
python3 -B "$r/scripts/check_exception.py" "$d/census" "$r/certificates/exception.jsonl" >> "$d/out"
diff -u "$r/certificates/exception.txt" "$d/out"
python3 -B "$r/scripts/even_q4_shapes.py" > even_q4_shapes.raw
python3 -B "$r/scripts/odd_q4_shapes.py" > odd_q4_shapes.raw
python3 -B "$r/scripts/check.py" "$r/certificates/small.jsonl" "$r/certificates/bip.jsonl" "$ledger" "$r/certificates/residual.sha256"
tail -2 "$d/out"
