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
 c++ -O3 -std=c++17 "$r/scripts/cutfast.cpp" -o "$d/cut"
 "$d/cut" 1970 > "$d/hist"
 ledger=$d/hist
fi
test "$(sha256sum "$ledger" | cut -d' ' -f1)" = "$(cat "$r/certificates/hist.sha256")"
c++ -O3 -std=c++17 "$r/scripts/even_q14.cpp" -o "$d/even"
"$d/even" > even_q14_cpp.raw 2> "$d/even.count"
diff -u "$r/certificates/even.count" "$d/even.count"
python3 -B "$r/scripts/odd_q14_shapes.py" > odd_q14_shapes.raw
python3 -B "$r/scripts/check_ordinary.py" "$r/certificates/ordinary.jsonl.gz" "$r/certificates/core.jsonl"
python3 -B "$r/scripts/scope.py" "$ledger" > "$d/stats"
diff -u "$r/certificates/scope.txt" "$d/stats"
cat "$d/stats"
