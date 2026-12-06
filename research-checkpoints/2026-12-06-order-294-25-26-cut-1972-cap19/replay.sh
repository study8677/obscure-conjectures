#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
r=$(pwd)
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
case ${1-} in /*) ledger=$1;; ?*) ledger=$r/$1;; esac
cd "$d"
if [ -z "${ledger-}" ]; then
 c++ -O3 -std=c++17 "$r/scripts/cutfast.cpp" -o "$d/f"
 "$d/f" 1972 > "$d/hist"
 ledger=$d/hist
fi
test "$(sha256sum "$ledger" | cut -d' ' -f1)" = "$(cat "$r/certificates/hist.sha256")"
python3 -B "$r/scripts/even_q4_shapes.py" > even_q4_shapes.raw
python3 -B "$r/scripts/odd_q4_shapes.py" > odd_q4_shapes.raw
python3 -B "$r/scripts/check.py" "$r/certificates/nonbip.jsonl" "$r/certificates/small39.json"
python3 -B "$r/scripts/cut1972_cap19extra.py" "$ledger" > "$d/count"
diff -u "$r/certificates/count.txt" "$d/count"
cat "$d/count"
