#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
src=../2026-12-05-order-192-first
prep=../2026-12-05-order-144-rank-five-first-slice/scripts/make_gram.py
pref=../2026-12-05-order-192-rank5-gram-prefix-intervals/scripts/make_gram_prefix.py
python3 "$prep" "$src/gram_frames.cpp" "$pref" "$t/gram.cpp"
g++ -O3 -std=c++17 "$t/gram.cpp" -o "$t/gram"
while read -r k rest;do
 "$t/gram" 144_15_16_5 0 0 "$k" "$k" > "$t/rows"
 zstd -dc "first-$k.jsonl.zst" > "$t/cert"
 PYTHONDONTWRITEBYTECODE=1 PYTHONPATH="$src" python3 scripts/verify.py "$k" "$t/rows" "$t/cert"
done < AUDIT.txt | tee "$t/audit"
cmp "$t/audit" AUDIT.txt
