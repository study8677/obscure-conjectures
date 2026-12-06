#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
python3 -B scripts/check.py certificates "$d/remaining"
test "$(sha256sum "$d/remaining" | cut -d ' ' -f1)" = "$(cat certificates/remaining.sha256)"
