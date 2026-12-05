#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
src=../2026-12-05-order-192-first
sha256sum -c SHA256SUMS
python3 scripts/make_gram.py "$src/gram_frames.cpp" "$t/gram.cpp"
g++ -std=c++17 -O3 "$t/gram.cpp" -o "$t/gram"
for x in 144_23_24_3 144_21_22_4; do
 "$t/gram" "$x" > "$t/rows"
 zstd -dc "$x.jsonl.zst" > "$t/cert"
 PYTHONDONTWRITEBYTECODE=1 PYTHONPATH="$src" python3 scripts/verify.py "$x" "$t/rows" "$t/cert"
done | tee "$t/audit"
cmp "$t/audit" AUDIT.txt
