#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
dir=$(pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
case ${1-} in /*) ledger=$1;; ?*) ledger=$dir/$1;; esac
cd "$work"
python3 -B "$dir/scripts/even_q9_fast.py" > even_q9_fast.raw
python3 -B "$dir/scripts/odd_q9_shapes.py" > odd_q9_shapes.raw
python3 -B "$dir/scripts/check.py" "$dir/certificates/hist.txt" "$dir/certificates/small.jsonl.gz" ${ledger:+"$ledger"}
