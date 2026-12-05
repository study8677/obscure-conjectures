#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
src=../2026-12-05-order-192-first
pre=../2026-12-05-order-192-rank5-gram-prefix-intervals/scripts/make_gram_prefix.py
check=../2026-12-05-integral-audit-through149/scripts
gram=../2026-12-05-order-198-rank-six-upper-pairings/scripts/make_gram.py
python3 scripts/check_counts.py | cmp - STRUCTURE.json
(cd certificates; sha256sum -c SHA256SUMS)
python3 "$gram" "$src/gram_frames.cpp" "$pre" "$t/gram.cpp"
sed -e 's/using V=array<int,5>/using V=array<int,6>/' -e 's/constexpr int R=5;/constexpr int R=6;/' "$check/verify_cap_fast.cpp" > "$t/verifycap.cpp"
g++ -O3 -std=c++17 "$t/gram.cpp" -o "$t/gram"
g++ -O3 -std=c++17 "$t/verifycap.cpp" -o "$t/verifycap"
for spec in '0 2 3' '0 2 4' '1 1 3';do
 read -r c k j <<< "$spec"
 "$t/gram" 198_15_16_6 "$c" "$c" "$k" "$k" "$j" "$j" > "$t/empty"
 test ! -s "$t/empty"
done
"$t/gram" 198_15_16_6 0 0 2 2 2 2 |
 "$t/verifycap" 6 90 108 2 5 120 3 /dev/stdin \
 <(zstd -dc certificates/0-2-2.capacity.zst) > "$t/left" 2>"$t/count"
test ! -s "$t/left"
grep -Fx '39079 checked, 0 kept' "$t/count"
printf 'No-low first product 2 and one additional upper subpartition closed\n'
