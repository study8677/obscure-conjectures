#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf -- "$t"' EXIT
c++ -O2 -std=c++20 scripts/e7orbits.cpp -o "$t/e7"
"$t/e7" > "$t/stars"
test "$(wc -l < "$t/stars")" -eq 1385
gzip -dc certificates/e7-cert.jsonl.gz > "$t/cert.jsonl"
PYTHONDONTWRITEBYTECODE=1 python3 scripts/certify.py verify "$t/cert.jsonl" < "$t/stars" 2> "$t/counts"
cmp certificates/replay.txt "$t/counts"
cat "$t/counts"
