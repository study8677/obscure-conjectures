#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
p=$(mktemp -d)
trap 'rm -rf "$p"' EXIT
prior=${R4_PRIOR:-../../2026-12-05-order-220-rank-four-bases/scripts}
if [ ! -d "$prior" ]; then prior=repo/2026-12-05-order-220-rank-four-bases/scripts; fi
c++ -std=c++17 -O3 "$prior/gram.cpp" -o "$p/gram"
c++ -std=c++17 -O3 "$prior/pairs.cpp" -o "$p/pairs"
for k in 0 1 2 3 4; do (
  cat certificates/"$k".part.* >"$p/$k.xz"
  "$p/gram" 220_30_31_4 "$k" "$k" 2>"$p/$k.gram" | "$p/pairs" 2>"$p/$k.pairs" | tee "$p/$k.bases" |
    python3 -I cert_support.py verify "$p/$k.xz" | diff - "certificates/$k.txt"
  h=$(awk '/retained basis census sha256/{print $5}' "$prior/../certificates/$k.txt")
  printf '%s  %s\n' "$h" "$p/$k.bases" | sha256sum -c --status
) & pid[$k]=$!; done
for k in 0 1 2 3 4; do wait "${pid[$k]}"; done
cat certificates/{0,1,2,3,4}.txt
