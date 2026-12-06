#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
if [ "$#" -gt 0 ]; then
case "$1" in /*) ledger=$1;; *) ledger="$(pwd)/$1";; esac
fi
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
if [ "${ledger-}" = "" ]; then
    gzip -dc certificates/projection.txt.gz >"$d/projection"
    ledger="$d/projection"
fi
python3 -B scripts/check.py 1952 "$ledger" certificates/input.sha256 certificates "$d/remaining"
test "$(sha256sum "$d/remaining" | cut -d ' ' -f1)" = "$(cat certificates/remaining.sha256)"
