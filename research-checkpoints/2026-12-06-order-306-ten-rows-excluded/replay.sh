#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "\${BASH_SOURCE[0]}")"
export PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
python3 scripts/marked_check.py verify > /dev/null
c++ -O3 -std=c++17 scripts/gram.cpp -o "$tmp/gram"
for key in 306-47-49-a6 306-56-57 306-62-63 306-73-75; do
 "$tmp/gram" "$key" > "$tmp/$key.bases"
 if [[ "$key" != '306-73-75' ]]; then
   awk '{print NR" "$0}' "$tmp/$key.bases" | python3 scripts/verify.py "$key" verify "certificates/$key.certs.gz"
 else
   test ! -s "$tmp/$key.bases"
   printf '%s\n' 'bases=0; no opposite-norm code'
 fi
done > "$tmp/replay.txt"
cmp "$tmp/replay.txt" certificates/replay.txt
cat "$tmp/replay.txt"
python3 scripts/remaining_rank_two.py "$tmp/306-62-63.bases"
