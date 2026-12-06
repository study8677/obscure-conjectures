#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
r=$(pwd);d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
case ${1-} in /*) ledger=$1;; ?*) ledger="$r/$1";; esac
if [ -z "${ledger-}" ]; then
 gzip -dc ../2026-12-06-order-294-25-26-cut-1956-projection/certificates/residual.txt.gz >"$d/input"
 ledger="$d/input"
fi
test "$(sha256sum "$ledger"|cut -d' ' -f1)" = "$(cat certificates/projection.sha256)"
python3 -B scripts/cut1956-universal-packing.py
python3 -B scripts/filter.py <"$ledger" >"$d/filtered"
test "$(sha256sum "$d/filtered"|cut -d' ' -f1)" = "$(cat certificates/input.sha256)"
python3 -B scripts/check.py 1956 "$d/filtered" certificates >"$d/out"
gzip -dc certificates/exact.txt.gz >"$d/expected"
diff -u "$d/expected" "$d/out"
head -1 "$d/out"
