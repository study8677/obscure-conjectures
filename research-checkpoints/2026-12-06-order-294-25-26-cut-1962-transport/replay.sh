#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
case ${1-} in /*) ledger=$1;; ?*) ledger="$(pwd)/$1";; esac
if [ -z "${ledger-}" ]; then
 f=../2026-12-06-order-294-25-26-cut-1962-first
 c++ -std=c++17 -O3 -pthread "$f/scripts/cut1962-grouped.cpp" -o "$d/cut"
 mkdir "$d/parts"
 p=${JOBS:-6}
 case "$p" in ''|*[!0-9]*) exit 2;; esac
 test "$p" -gt 0
 "$d/cut" 1962 "$p" "$d/parts" >"$d/screen"
 diff -u "$f/certificates/screen.txt" "$d/screen"
 i=0;: >"$d/hist.raw"
 while [ "$i" -lt "$p" ]; do
   cat "$d/parts/s$i.rows" >>"$d/hist.raw"
   i=$((i+1))
 done
 ledger=$d/hist.raw
fi
test "$(sha256sum "$ledger" | cut -d' ' -f1)" = "$(cat certificates/hist.sha256)"
python3 -B scripts/check.py 1962 "$ledger" certificates > "$d/out"
gzip -dc certificates/exact.txt.gz >"$d/expected"
diff -u "$d/expected" "$d/out"
head -1 "$d/out"
