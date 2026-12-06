#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf -- "$t"' EXIT
export PYTHONDONTWRITEBYTECODE=1
c++ -O2 -std=c++20 scripts/e6.cpp -o "$t/e6"
"$t/e6" > "$t/stars"
test "$(wc -l < "$t/stars")" -eq 1024
gzip -dc certificates/star.jsonl.gz > "$t/star.jsonl"
gzip -dc certificates/graph.jsonl.gz > "$t/graph.jsonl"
python3 scripts/e6-certify.py verify "$t/star.jsonl" < "$t/stars" 2> "$t/star.log"
test "$(sed -n '1p' "$t/star.log")" = 'exact E6 stars excluded: 1012; left: 12'
python3 scripts/e6-all-rosters.py "$t/star.log" > "$t/roster.log"
python3 scripts/finalcert.py verify "$t/graph.jsonl" > "$t/certified"
grep '^ROSTER ' "$t/roster.log" > "$t/open"
cmp "$t/open" "$t/certified"
test "$(wc -l < "$t/open")" -eq 60
echo 'E6 stars 1024; star certificates 1012; remaining stars 12; additional low-graph certificates 60; open 0'
