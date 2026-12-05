#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
src=../2026-12-05-order-192-first
check=../2026-12-05-integral-audit-through149/scripts
python3 scripts/make_gram.py "$src/gram_frames.cpp" "$t/gram.cpp"
g++ -O3 -std=c++17 "$t/gram.cpp" -o "$t/gram"
"$t/gram" 198_28_31_4 > "$t/rows"
sha256sum < "$t/rows" | cmp - RAW.sha256
PYTHONDONTWRITEBYTECODE=1 PYTHONPATH="$check" python3 scripts/check.py \
 "$t/rows" <(zstd -dc CERTIFICATE.jsonl.zst)
