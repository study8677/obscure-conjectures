#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "\${BASH_SOURCE[0]}")"
export PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
python3 scripts/check.py verify > /dev/null
c++ -O1 -std=c++17 scripts/gram.cpp -o "$tmp/gram"
for key in 310-57-59 310-65-68 310-69-72; do
 "$tmp/gram" "$key" | awk '{print NR" "$0}' | python3 scripts/verify.py "$key" verify "certificates/$key.certs.gz"
done > "$tmp/replay.txt"
cmp "$tmp/replay.txt" certificates/replay.txt
cat "$tmp/replay.txt"
