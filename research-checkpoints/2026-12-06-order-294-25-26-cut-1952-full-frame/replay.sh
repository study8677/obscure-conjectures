#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
gzip -dc certificates/transport.txt.gz >"$d/input"
python3 -B scripts/check.py "$d/input" certificates/input.sha256 certificates/dual.json "$d/remaining"
test "$(sha256sum "$d/remaining" | cut -d ' ' -f1)" = "$(cat certificates/remaining.sha256)"
