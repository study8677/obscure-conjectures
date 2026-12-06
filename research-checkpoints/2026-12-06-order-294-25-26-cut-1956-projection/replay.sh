#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
r=$(pwd);d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
case ${1-} in /*) ledger=$1;; ?*) ledger="$r/$1";; esac
if [ -z "${ledger-}" ];then
 f=../2026-12-06-order-294-25-26-cut-1956-first
 c++ -std=c++17 -O3 -pthread "$f/scripts/cut1956-grouped.cpp" -o "$d/cut"
 mkdir "$d/parts"
 p=${JOBS:-6}
 case "$p" in ''|*[!0-9]*) exit 2;;esac
 test "$p" -gt 0
 "$d/cut" 1956 "$p" "$d/parts" >"$d/screen"
 diff -u "$f/certificates/screen.txt" "$d/screen"
 i=0; : >"$d/input"
 while [ "$i" -lt "$p" ];do
   cat "$d/parts/s$i.rows" >>"$d/input"
   i=$((i+1))
 done
 ledger=$d/input
fi
test "$(sha256sum "$ledger"|cut -d' ' -f1)" = "$(cat certificates/input.sha256)"
python3 -B scripts/layouts.py
python3 -B scripts/check.py certificates/dual.json "$ledger" "$d/residual" >"$d/scope"
diff -u certificates/scope.txt "$d/scope"
test "$(sha256sum "$d/residual"|cut -d' ' -f1)" = "$(cat certificates/residual.sha256)"
gzip -dc certificates/residual.txt.gz >"$d/expected"
cmp "$d/residual" "$d/expected"
cat "$d/scope"
