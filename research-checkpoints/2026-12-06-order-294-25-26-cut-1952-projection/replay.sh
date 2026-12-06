#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
p=$(pwd);d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
up=../2026-12-06-order-294-unrestricted-q-cap25
first=../2026-12-06-order-294-25-26-cut-1952-first
if [ "$#" -lt 1 ]; then
    cat "$first"/certificates/rows-*.xzpart | xz -dc >"$d/rows"
    ledger="$d/rows"
else
    ledger=$1
fi
if [ "$#" -lt 2 ]; then
    python3 -B "$up/scripts/exception-universal.py" >"$d/exception.raw"
    shapes="$d/exception.raw"
else
    shapes=$2
fi
if [ "$#" -lt 3 ]; then
    ex="$up/certificates/exception.jsonl"
else
    ex=$3
fi
python3 -B scripts/check_q9.py "$shapes" "$ex" certificates/q9-graph.json
python3 -B scripts/check.py "$ledger" certificates/input.sha256 certificates "$d/remaining"
test "$(sha256sum "$d/remaining" | cut -d ' ' -f1)" = "$(cat certificates/remaining.sha256)"
wc -l "$d/remaining"
