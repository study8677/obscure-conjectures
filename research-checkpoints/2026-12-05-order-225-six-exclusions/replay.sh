#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
p=$(mktemp -d); trap 'rm -rf "$p"' EXIT
c++ -std=c++17 -O3 gram.cpp -o "$p/gram"
for k in 225-27-28 225-51-52; do
 "$p/gram" "$k" | awk '{print NR-1,$0}' | python3 -I cert225.py "$k" verify "certificates/$k.gz" | diff - "certificates/$k.txt"
done
python3 -I cut.py | diff - certificates/cuts.txt
(cd e7 && python3 roots.py | python3 directions.py 14 16) | diff - certificates/e7-directions.txt
python3 -I e7/check.py
cat certificates/*.txt
