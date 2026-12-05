#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
src=../2026-12-05-order-192-first
pref=../2026-12-05-order-192-rank5-gram-prefix-intervals/scripts/make_gram_prefix.py
python3 scripts/make_gram.py "$src/gram_frames.cpp" "$pref" "$t/gram.cpp"
g++ -O3 -std=c++17 "$t/gram.cpp" -o "$t/gram"
g++ -O3 -std=c++17 scripts/project.cpp -o "$t/project"
g++ -O3 -std=c++17 scripts/discriminant.cpp -o "$t/discriminant"
"$t/gram" 144_15_16_5 0 0 -7 -7 -7 -7 | zstd -q -o "$t/raw.zst"
zstd -dc "$t/raw.zst" | sha256sum | cmp - RAW.sha256
zstd -dc "$t/raw.zst" |
 "$t/project" 2>"$t/proj.log" |
 awk -F '\t' -v f="$t/project.ids" '{print $1>f; print $2}' |
 "$t/discriminant" 2>"$t/disc.log" |
 awk -F '\t' -v f="$t/discriminant.ids" '{print $1>f;print}' |
 sha256sum | cmp - RETAINED.sha256
cmp "$t/project.ids" <(zstd -dc PROJECT.zst)
cmp "$t/discriminant.ids" <(zstd -dc DISCRIMINANT.zst)
awk 'NR==1 {n=$1;p=$3;k=$5}NR==2 {if ($1!=k)exit 1;print n,p,k,$3,k-$3}' \
 "$t/proj.log" "$t/disc.log" | cmp - COUNTS
printf '180870 bases: 69679 excluded, 111191 retained\n'
