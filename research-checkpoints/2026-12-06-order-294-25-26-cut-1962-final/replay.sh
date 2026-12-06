#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
r=$(pwd);d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
ledger=${1:-"$r/../2026-12-06-order-294-25-26-cut-1962-transport/certificates/exact.txt.gz"}
case "$ledger" in /*) ;; *) ledger="$(pwd)/$ledger";; esac
cd "$d"
python3 -B "$r/scripts/even_q4_shapes.py" >even_q4_shapes.raw
python3 -B "$r/scripts/odd_q4_shapes.py" >odd_q4_shapes.raw
python3 -B "$r/scripts/check_small.py" "$r/certificates/small.jsonl"
python3 -B "$r/scripts/exception_q04_cap21.py" >exception.raw
grep '^m ' exception.raw >exception.out
python3 -B "$r/scripts/check_exception.py" exception.raw "$r/certificates/exception.jsonl" >>exception.out
diff -u "$r/certificates/exception.txt" exception.out
python3 -B "$r/scripts/check_ledger.py" "$ledger" "$r/certificates/residual.sha256" >scope.out
diff -u "$r/certificates/scope.txt" scope.out
cat scope.out
