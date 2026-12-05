#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
p="$(mktemp -d)"
trap 'rm -rf "$p"' EXIT
c++ -std=c++17 -O3 scripts/gram.cpp -o "$p/gram"
c++ -std=c++17 -O3 scripts/pairs.cpp -o "$p/pairs"
verify() {
 local k=$1
 "$p/gram" 220_30_31_4 "$k" "$k" 2>"$p/gram$k" |
   "$p/pairs" 2>"$p/pairs$k" | sha256sum | cut -d' ' -f1 >"$p/hash$k"
 {
   cat "$p/gram$k" "$p/pairs$k"
   printf 'retained basis census sha256 '
   cat "$p/hash$k"
 } >"$p/$k"
 diff -u "certificates/$k.txt" "$p/$k"
}
for k in 0 1 2 3 4; do verify "$k" & pids[$k]=$!;done
for k in 0 1 2 3 4; do wait "${pids[$k]}"; done
echo 'Order 220 rank-four screen: 21,516 retained of 182,664 enumerated bases'
