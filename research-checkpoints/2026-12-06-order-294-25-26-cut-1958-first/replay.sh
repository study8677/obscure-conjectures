#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
case ${1-} in /*) ledger=$1;; ?*) ledger="$(pwd)/$1";; esac
if [ -z "${ledger-}" ]; then
 c++ -std=c++17 -O3 -pthread scripts/cut1958-grouped.cpp -o "$d/cut"
 mkdir "$d/parts"
 threads=${JOBS:-6}
 case "$threads" in *[!0-9]*|'') exit 2 ;; esac
 test "$threads" -gt 0
 "$d/cut" 1958 "$threads" "$d/parts" >"$d/screen"
 i=0
 : >"$d/hist.raw"
 while [ "$i" -lt "$threads" ]; do
   cat "$d/parts/s$i.rows" >>"$d/hist.raw"
   i=$((i+1))
 done
 diff -u certificates/screen.txt "$d/screen"
 ledger="$d/hist.raw"
fi
test "$(sha256sum "$ledger" | cut -d' ' -f1)" = "$(cat certificates/hist.sha256)"
python3 -B scripts/cut1958-rank-saturation.py >"$d/saturation"
diff -u certificates/saturation.txt "$d/saturation"
python3 -B scripts/check_rows.py 1958 < "$ledger" >"$d/scope"
diff -u certificates/scope.txt "$d/scope"
cat certificates/screen.txt "$d/scope"
