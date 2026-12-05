#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d="$(mktemp -d)"
trap 'rm -rf "$d"' EXIT
cp e8_center_187.py e8_even24_double_independent.py SHA256SUMS "$d/"
g++ -std=c++20 -O3 verify_e8_even24_enum.cpp -o "$d/search"
cd "$d"
./search > E8_EVEN24_INDEPENDENT.out
sha256sum -c SHA256SUMS
test "$(wc -l < E8_EVEN24_INDEPENDENT.out)" -eq 5760
python3 e8_even24_double_independent.py > survivors.txt
test ! -s survivors.txt
echo "PASS: 5,760 orientations checked; no possible full E8 component."
