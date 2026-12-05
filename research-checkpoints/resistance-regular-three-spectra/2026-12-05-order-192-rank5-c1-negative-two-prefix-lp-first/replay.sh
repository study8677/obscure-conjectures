#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root="$PWD/.."
base="$root/2026-12-05-order-192-first"
small="$root/2026-12-05-order-192-rank5-small-partitions"
compact="$root/2026-12-05-order-192-degree29-first-batches"
picker="$root/2026-12-05-order-192-rank5-c1-zero-c0-negone-lp-batch/scripts/select_sparse.py"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
sha256sum -c CHUNKS.sha256
read -r cut first n cert < COUNTS
cat cert-[0-9]* | zstd -dc > "$t/results"
test "$(wc -l < "$t/results")" -eq "$cert"
g++ -O3 -std=c++17 "$base/gram_frames.cpp" -o "$t/gram"
g++ -O3 -std=c++17 "$small/short_dual_conditional_keep.cpp" -o "$t/short"
python3 scripts/replay_prefix.py "$t/gram" "$t/short" "$cut" "$first" "$n" > "$t/raw"
python3 "$picker" "$t/raw" "$t/results" > "$t/selected"
PYTHONPATH="$base:$compact" python3 "$small/scripts/verify_lp.py" "$t/selected" "$t/results"
