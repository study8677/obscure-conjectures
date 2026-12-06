#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
r=$(pwd)
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
case ${1-} in /*) ledger=$1;; ?*) ledger=$r/$1;; esac
if [ -z "${ledger-}" ]; then
 p=${JOBS:-4}
 case "$p" in ''|*[!0-9]*) exit 2;; esac
 test "$p" -ge 1
 c++ -O3 -std=c++17 scripts/cutfast_balanced.cpp -o "$d/cut"
 i=0;pids=
 while [ "$i" -lt "$p" ]; do
  "$d/cut" 1968 "$i" "$p" > "$d/$i.rows" 2> "$d/$i.summary" &
  pids="$pids $!";i=$((i+1))
 done
 for pid in $pids; do wait "$pid"; done
 i=0;: > "$d/hist"
 while [ "$i" -lt "$p" ]; do cat "$d/$i.rows" >> "$d/hist";i=$((i+1));done
 python3 -B scripts/merge_summary.py "$d"/*.summary > "$d/summary"
 diff -u certificates/screen.txt "$d/summary"
 ledger=$d/hist
fi
test "$(sha256sum "$ledger" | cut -d' ' -f1)" = "$(cat certificates/hist.sha256)"
r=$(pwd)
cd "$d"
python3 -B "$r/scripts/exception_q04_cap21.py" > "$d/E"
grep '^m ' "$d/E" > "$d/out"
python3 -B "$r/scripts/check_exception.py" "$d/E" "$r/certificates/dual.jsonl" >> "$d/out"
diff -u "$r/certificates/exception.txt" "$d/out"
tail -2 "$d/out"
python3 -B "$r/scripts/even_q4_shapes.py" > even_q4_shapes.raw
python3 -B "$r/scripts/odd_q4_shapes.py" > odd_q4_shapes.raw
python3 -B "$r/scripts/check_small.py" "$r/certificates/small.jsonl"
python3 -B "$r/scripts/scope.py" "$ledger" > "$d/scope"
diff -u "$r/certificates/scope.txt" "$d/scope"
cat "$d/scope"
