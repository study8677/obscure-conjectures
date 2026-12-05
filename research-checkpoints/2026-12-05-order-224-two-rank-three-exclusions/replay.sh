#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
p=$(mktemp -d); trap 'rm -rf "$p"' EXIT
c++ -std=c++17 -O3 gram.cpp -o "$p/gram"
for k in 24-25 32-33; do
 "$p/gram" "$k" | awk '{print NR-1,$0}' | python3 -I cert224.py "$k" verify "certificates/$k.gz" | diff - "certificates/$k.txt"
done
cat certificates/{24-25,32-33}.txt
