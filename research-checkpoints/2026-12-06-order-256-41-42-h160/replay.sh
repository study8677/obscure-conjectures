#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
k=256-41-42-8-160
for x in gram filter certify_fast; do c++ -O3 -std=c++17 "scripts/$x.cpp" -o "$t/$x"; done
cat certificates/moments.xz.* |xz -dc |python3 -I scripts/split_proof.py "$t/proof.tsv" "$t/aux"
test ! -s "$t/aux"
"$t/gram" "$k" 0 4 -100000 100000 -100000 100000 -100000 100000 2>"$t/gram.txt" |
 "$t/filter" "$k" 2>"$t/filter.txt" | "$t/certify_fast" "$t/proof.tsv" "$k" >"$t/local.txt" 2>"$t/proof.txt"
diff -u certificates/gram.txt "$t/gram.txt"
diff -u certificates/filter.txt "$t/filter.txt"
grep -Fx 'full filtered count 46700; checked exact m/p 46699; auxiliary 1' "$t/proof.txt"
test "$(wc -l <"$t/local.txt")" = 1
test "$(awk '{print $1}' "$t/local.txt")" = 117031
gzip -dc certificates/branches.jsonl.gz >"$t/branches.jsonl"
python3 scripts/local.py "$k" "$t/local.txt" "$t/branches.jsonl"
