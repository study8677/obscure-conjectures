#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
own="$(pwd)"
base="$own/../2026-12-05-order-192-first"
small="$own/../2026-12-05-order-192-rank5-small-partitions"
mom="$own/../2026-12-05-order-192-rank5-dual-moment-counts"
iter="$own/../2026-12-05-order-192-rank5-dual-moment-fixed-point"
cap="$own/../2026-12-05-order-192-rank5-dual-moment-capacity"
sign="$own/../2026-12-05-order-192-rank5-dual-sign-class"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
sha256sum -c ARCHIVE.sha256
read -r cut first n cl b mc m ic i cc c sc s < COUNTS
g++ -O3 -std=c++17 "$base/gram_frames.cpp" -o "$t/gram"
g++ -O3 -std=c++17 "$small/short_dual_conditional_keep.cpp" -o "$t/short"
g++ -O3 -std=c++17 "$mom/short_dual_moments.cpp" -o "$t/moment"
g++ -O3 -std=c++17 "$iter/short_dual_iter.cpp" -o "$t/iter"
g++ -O3 -std=c++17 "$cap/short_dual_capacity.cpp" -o "$t/capacity"
g++ -O3 -std=c++17 "$sign/short_dual_signclass.cpp" -o "$t/signclass"
"$t/gram" 192_21_22_5 "$cut" "$cut" "$first" "$first" 2>"$t/g.log" |
 "$t/short" 61 60 keep 2>"$t/s.log" > "$t/raw"
grep -Eq "bases $n$" "$t/g.log"
grep -Eq "^$n rows, $cl closed" "$t/s.log"
test "$(wc -l < "$t/raw")" -eq "$b"
cut -f1 "$t/raw" | cmp - <(zstd -dc retained-indices.txt.zst)
cut -f2- "$t/raw" > "$t/current"
stage() {
 local bin="$1" closed="$2" keep="$3"
 "$t/$bin" 61 60 < "$t/current" > "$t/status"
 cmp "$t/status" <(zstd -dc "$bin.status.zst")
 test "$(awk '$2=="CLOSED"{n++}END{print n+0}' "$t/status")" -eq "$closed"
 paste "$t/current" "$t/status" | awk -F '\t' '$2~/ KEEP$/{print $1}' > "$t/next"
 test "$(wc -l < "$t/next")" -eq "$keep"
 mv "$t/next" "$t/current"
}
stage moment "$mc" "$m";stage iter "$ic" "$i";stage capacity "$cc" "$c";stage signclass "$sc" "$s"
