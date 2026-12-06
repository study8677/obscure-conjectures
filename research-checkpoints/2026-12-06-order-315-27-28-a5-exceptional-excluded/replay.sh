#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf -- "$t"' EXIT
export PYTHONDONTWRITEBYTECODE=1
c++ -O2 -std=c++20 scripts/e7orbits.cpp -o "$t/e7"
"$t/e7" > "$t/stars"
test "$(wc -l < "$t/stars")" -eq 1385
gzip -dc certificates/e7-cert.jsonl.gz > "$t/cert.jsonl"
python3 scripts/certify.py verify "$t/cert.jsonl" < "$t/stars" 2> "$t/stars.log"
cmp certificates/replay.txt "$t/stars.log"
python3 scripts/rosters.py "$t/stars.log" > "$t/result"
cmp certificates/rosters.txt "$t/result"
test "$(wc -l < "$t/result")" -eq 21
if grep -E 'OPEN-X|left' "$t/result"; then exit 1; fi
cat "$t/result"
