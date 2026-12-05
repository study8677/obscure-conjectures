#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
src=../2026-12-05-order-192-first
pre=../2026-12-05-order-192-rank5-gram-prefix-intervals/scripts/make_gram_prefix.py
check=../2026-12-05-integral-audit-through149/scripts
gram=../2026-12-05-order-198-rank-six-upper-pairings/scripts/make_gram.py
(cd certificates; sha256sum -c SHA256SUMS)
python3 "$gram" "$src/gram_frames.cpp" "$pre" "$t/gram.cpp"
sed -e 's/using V=array<int,5>/using V=array<int,6>/' -e 's/constexpr int R=5;/constexpr int R=6;/' "$check/verify_cap_fast.cpp" > "$t/verifycap.cpp"
g++ -O3 -std=c++17 "$t/gram.cpp" -o "$t/gram"
g++ -O3 -std=c++17 "$t/verifycap.cpp" -o "$t/verifycap"
for k in 3 4;do
 "$t/gram" 198_15_16_6 0 0 1 1 "$k" "$k" > "$t/empty"
 test ! -s "$t/empty"
done
"$t/gram" 198_15_16_6 1 1 1 1 2 2 |
 "$t/verifycap" 6 90 108 2 5 120 3 /dev/stdin \
 <(cat certificates/chunk-* | zstd -dc) > "$t/left" 2>"$t/count"
test ! -s "$t/left"
grep -Fx '229633 checked, 0 kept' "$t/count"
