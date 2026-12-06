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
python3 -B scripts/check.py
python3 -B scripts/cut1968_struct.py "$ledger" > "$d/scope"
diff -u certificates/scope.txt "$d/scope"
cat certificates/screen.txt "$d/scope"
