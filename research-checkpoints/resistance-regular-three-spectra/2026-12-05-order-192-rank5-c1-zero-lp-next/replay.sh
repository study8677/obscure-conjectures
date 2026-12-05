#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
own="$(pwd)"
base="$own/../2026-12-05-order-192-first"
small="$own/../2026-12-05-order-192-rank5-small-partitions"
compact="$own/../2026-12-05-order-192-degree29-first-batches"
prior="$own/../2026-12-05-order-192-rank5-c1-zero-c0-negone-lp-batch"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
sha256sum -c ARCHIVE.sha256
zstd -dc certificates.jsonl.zst > "$t/results"
g++ -O3 -std=c++17 "$base/gram_frames.cpp" -o "$t/gram"
g++ -O3 -std=c++17 "$small/short_dual_conditional_keep.cpp" -o "$t/short"
"$t/gram" 192_21_22_5 1 1 0 0 2>"$t/gram.log" | "$t/short" 61 60 keep > "$t/raw"
grep -Eq 'bases 1298374$' "$t/gram.log"
test "$(wc -l < "$t/raw")" -eq 111193
test "$(wc -l < "$t/results")" -eq 2250
python3 "$prior/scripts/select_sparse.py" "$t/raw" "$t/results" > "$t/selected"
PYTHONPATH="$base:$compact" python3 "$small/scripts/verify_lp.py" "$t/selected" "$t/results"
