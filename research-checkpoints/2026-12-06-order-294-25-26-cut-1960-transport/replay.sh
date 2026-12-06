#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
case ${1-} in /*) ledger=$1;; ?*) ledger="$(pwd)/$1";; esac
if [ -z "${ledger-}" ]; then
 gzip -dc ../2026-12-06-order-294-25-26-cut-1960-projection/certificates/residual.txt.gz >"$d/input"
 ledger="$d/input"
fi
test "$(sha256sum "$ledger"|cut -d' ' -f1)" = "$(cat certificates/hist.sha256)"
python3 -B scripts/check.py 1960 "$ledger" certificates > "$d/out"
gzip -dc certificates/exact.txt.gz >"$d/expected"
diff -u "$d/expected" "$d/out"
head -1 "$d/out"
