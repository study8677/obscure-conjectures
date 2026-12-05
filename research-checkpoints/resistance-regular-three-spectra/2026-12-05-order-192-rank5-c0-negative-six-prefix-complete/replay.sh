#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
own="$PWD"
parent="$own/.."
base="$parent/2026-12-05-order-192-first"
shared="$parent/2026-12-05-order-192-rank5-small-partitions"
mom="$parent/2026-12-05-order-192-rank5-dual-moment-counts"
iter="$parent/2026-12-05-order-192-rank5-dual-moment-fixed-point"
cap="$parent/2026-12-05-order-192-rank5-dual-moment-capacity"
sign="$parent/2026-12-05-order-192-rank5-dual-sign-class"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
sha256sum -c ARCHIVE.sha256
read -r cut first n last c1 c2 c3 c4 < COUNTS
g++ -O3 -std=c++17 "$base/gram_frames.cpp" -o "$t/gram"
g++ -O3 -std=c++17 "$shared/short_dual_conditional_keep.cpp" -o "$t/short"
g++ -O3 -std=c++17 "$mom/short_dual_moments.cpp" -o "$t/mom"
g++ -O3 -std=c++17 "$iter/short_dual_iter.cpp" -o "$t/iter"
g++ -O3 -std=c++17 "$cap/short_dual_capacity.cpp" -o "$t/cap"
g++ -O3 -std=c++17 "$sign/short_dual_signclass.cpp" -o "$t/sign"
python3 scripts/replay_prefix.py "$t/gram" "$t/short" "$cut" "$first" "$n" > "$t/initial"
cut -f1 "$t/initial" | cmp - <(zstd -dc retained-indices.zst)
test "$(tail -1 "$t/initial" | cut -f1)" -eq "$last"
stage() {
 local from="$1" to="$2" bin="$3" status="$4" count="$5"
 cut -f2- "$t/$from" | "$t/$bin" 61 60 > "$t/decisions"
 cmp "$t/decisions" <(zstd -dc "$status")
 paste "$t/$from" "$t/decisions" | awk -F '\t' '$3~/ KEEP$/{print $1 FS $2}' > "$t/$to"
 test "$(wc -l < "$t/$to")" -eq "$count"
}
stage initial s1 mom moment.status.zst "$c1"
stage s1 s2 iter iter.status.zst "$c2"
stage s2 s3 cap capacity.status.zst "$c3"
stage s3 s4 sign signclass.status.zst "$c4"
printf 'Exact screen exclusions among %s initial-screen survivors: %s; unresolved: %s\n' "$n" "$((n-c4))" "$c4"
