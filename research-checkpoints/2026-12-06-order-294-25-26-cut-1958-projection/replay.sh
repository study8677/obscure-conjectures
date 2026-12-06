#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
r=$(pwd);d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
f=../2026-12-06-order-294-25-26-cut-1964-high
python3 -B "$f/scripts/exception-wide-q18.py" >"$d/exception.raw"
python3 -B scripts/pure12_census.py "$d/exception.raw" >"$d/pure12.json"
cmp certificates/pure12.json "$d/pure12.json"
python3 -B scripts/target-1958-q12.py 1958 >"$d/target.txt"
test "$(sha256sum "$d/target.txt"|cut -d' ' -f1)" = "$(cat certificates/target.sha256)"
python3 -B scripts/check.py certificates/projection-forms.json "$d/target.txt" "$d/residual" >"$d/scope"
diff -u certificates/scope.txt "$d/scope"
cat "$d/scope"
