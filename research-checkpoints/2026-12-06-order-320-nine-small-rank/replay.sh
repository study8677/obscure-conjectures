#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "\${BASH_SOURCE[0]}")"
export PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
python3 scripts/check.py verify >/dev/null
c++ -O1 -std=c++17 scripts/gram.cpp -o "$tmp/gram"
while read -r key; do
 "$tmp/gram" "$key" | awk '{print NR" "$0}' | python3 scripts/verify.py "$key" verify "certificates/$key.certs.gz"
done < scripts/keys.txt > "$tmp/replay.txt"
cmp "$tmp/replay.txt" certificates/replay.txt
cat "$tmp/replay.txt"
