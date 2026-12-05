#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
src=../2026-12-05-order-192-first
pre=../2026-12-05-order-192-rank5-gram-prefix-intervals/scripts/make_gram_prefix.py
check=../2026-12-05-integral-audit-through149/scripts
(cd certificates; sha256sum -c SHA256SUMS)
python3 scripts/make_gram.py "$src/gram_frames.cpp" "$pre" "$t/gram.cpp"
sed -e 's/using V=array<int,5>/using V=array<int,6>/' -e 's/constexpr int R=5;/constexpr int R=6;/' "$check/verify_cap_fast.cpp" > "$t/verifycap.cpp"
g++ -O3 -std=c++17 "$t/gram.cpp" -o "$t/gram"
g++ -O3 -std=c++17 "$t/verifycap.cpp" -o "$t/verifycap"
for spec in '0 4' '1 3';do
 read -r c k <<< "$spec"
 "$t/gram" 198_15_16_6 "$c" "$c" "$k" "$k" > "$t/empty"
 test ! -s "$t/empty"
done
"$t/gram" 198_15_16_6 0 0 3 3 |
 PYTHONDONTWRITEBYTECODE=1 PYTHONPATH="$check" python3 scripts/verify_projection.py \
 <(zstd -dc certificates/0-3.projection.zst)
"$t/gram" 198_15_16_6 1 1 2 2 |
 "$t/verifycap" 6 90 108 2 5 120 3 /dev/stdin \
 <(zstd -dc certificates/1-2.capacity.zst) > "$t/left" 2>"$t/count"
test ! -s "$t/left"
grep -Fx '163722 checked, 0 kept' "$t/count"
printf 'Four rank-six partitions closed\n'
