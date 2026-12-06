#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
dir=$(pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
case ${1-} in /*) ledger=$1;; ?*) ledger=$dir/$1;; esac
cd "$work"
python3 -B "$dir/scripts/even_q4_shapes.py" > even_q4_shapes.raw
python3 -B "$dir/scripts/odd_q4_shapes.py" > odd_q4_shapes.raw
python3 -B "$dir/scripts/check.py" "$dir/certificates/hist.txt" "$dir/certificates/small.jsonl" "$dir/certificates/leaf.jsonl.gz" ${ledger:+"$ledger"}
