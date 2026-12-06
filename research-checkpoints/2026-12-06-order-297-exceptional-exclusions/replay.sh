#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf -- "$t"' EXIT
c++ -O3 -std=c++17 scripts/roots.cpp -o "$t/roots"
"$t/roots" >"$t/components"
grep -v '^COMP ' "$t/components" |diff - certificates/star-counts.txt
python3 -B scripts/verify.py "$t/components" certificates/cert.jsonl.gz |diff - certificates/checks.txt
python3 -B scripts/remaining.py "$t/components" |diff - certificates/remaining.txt
echo 'All 180 exceptional configurations excluded.'
