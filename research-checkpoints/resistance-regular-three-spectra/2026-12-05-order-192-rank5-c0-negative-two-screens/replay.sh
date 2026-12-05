#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
own="$(pwd)"
base="$own/../2026-12-05-order-192-first"
shared="$own/../2026-12-05-order-192-rank5-small-partitions"
mom="$own/../2026-12-05-order-192-rank5-dual-moment-counts"
iter="$own/../2026-12-05-order-192-rank5-dual-moment-fixed-point"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
sha256sum -c ARCHIVE.sha256
read -r mclosed irun iclosed rem < COUNTS
g++ -O3 -std=c++17 "$base/gram_frames.cpp" -o "$t/gram"
g++ -O3 -std=c++17 "$shared/short_dual_conditional_keep.cpp" -o "$t/short"
g++ -O3 -std=c++17 "$mom/short_dual_moments.cpp" -o "$t/mom"
g++ -O3 -std=c++17 "$iter/short_dual_iter.cpp" -o "$t/iter"
"$t/gram" 192_21_22_5 0 0 -2 -2 2>"$t/g.log" | "$t/short" 61 60 keep 2>"$t/s.log" > "$t/initial"
grep -Eq 'bases 699963$' "$t/g.log"
grep -Eq '^699963 rows, 682063 closed' "$t/s.log"
test "$(wc -l < "$t/initial")" -eq 17900
cut -f1 "$t/initial" | cmp - <(zstd -dc retained-indices.txt.zst)
cut -f2- "$t/initial" > "$t/base.rows"
"$t/mom" 61 60 < "$t/base.rows" > "$t/mom.status"
cmp "$t/mom.status" <(zstd -dc moment.status.zst)
test "$(grep -c ' CLOSED$' "$t/mom.status")" -eq "$mclosed"
paste "$t/base.rows" "$t/mom.status" | awk -F '\t' '$2~/ KEEP$/{print $1}' > "$t/iter.rows"
test "$(wc -l < "$t/iter.rows")" -eq "$irun"
"$t/iter" 61 60 < "$t/iter.rows" > "$t/iter.status"
cmp "$t/iter.status" <(zstd -dc iter.status.zst)
test "$(grep -c ' CLOSED$' "$t/iter.status")" -eq "$iclosed"
test "$(grep -c ' KEEP$' "$t/iter.status")" -eq "$rem"
