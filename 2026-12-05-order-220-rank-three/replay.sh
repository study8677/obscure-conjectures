#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
p="$(mktemp -d)"
trap 'rm -rf "$p"' EXIT
c++ -std=c++17 -O2 scripts/gram.cpp -o "$p/gram"
for v in 26 42; do
  "$p/gram" "220_${v}_$((v+1))_3" | python3 scripts/check.py "$v" > "$p/$v"
  diff -u "certificates/${v}.txt" "$p/$v"
done
echo 'Both rank-three order-220 spectra excluded'
