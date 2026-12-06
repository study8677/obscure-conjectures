#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
python3 scripts/rank_two.py verify
c++ -O3 -std=c++17 scripts/gram.cpp -o "$tmp/gram"
"$tmp/gram" 304-51-52 | awk '{print NR" "$0}' | python3 scripts/verify.py 304-51-52 verify certificates/certificates.jsonl.gz > "$tmp/rank-three.txt"
cmp certificates/rank-three.txt "$tmp/rank-three.txt"
cat "$tmp/rank-three.txt"
