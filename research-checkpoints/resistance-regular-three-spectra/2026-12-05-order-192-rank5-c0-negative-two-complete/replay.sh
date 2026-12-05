#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
own="$(pwd)"
base="$own/../2026-12-05-order-192-first"
shared="$own/../2026-12-05-order-192-rank5-small-partitions"
compact="$own/../2026-12-05-order-192-degree29-first-batches"
mom="$own/../2026-12-05-order-192-rank5-dual-moment-counts"
iter="$own/../2026-12-05-order-192-rank5-dual-moment-fixed-point"
prev="$own/../2026-12-05-order-192-rank5-c0-negative-two-screens"
cap="$own/../2026-12-05-order-192-rank5-dual-moment-capacity"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
for d in "$prev" "$cap" "$own";do (cd "$d";sha256sum -c ARCHIVE.sha256);done
g++ -O3 -std=c++17 "$base/gram_frames.cpp" -o "$t/gram"
g++ -O3 -std=c++17 "$shared/short_dual_conditional_keep.cpp" -o "$t/short"
g++ -O3 -std=c++17 "$mom/short_dual_moments.cpp" -o "$t/mom"
g++ -O3 -std=c++17 "$iter/short_dual_iter.cpp" -o "$t/iter"
g++ -O3 -std=c++17 "$cap/short_dual_capacity.cpp" -o "$t/cap"
"$t/gram" 192_21_22_5 0 0 -2 -2 2>"$t/g.log" | "$t/short" 61 60 keep 2>"$t/s.log" > "$t/initial"
grep -Eq 'bases 699963$' "$t/g.log"
grep -Eq '^699963 rows, 682063 closed' "$t/s.log"
test "$(wc -l < "$t/initial")" -eq 17900
cut -f1 "$t/initial" | cmp - <(zstd -dc "$prev/retained-indices.txt.zst")
stage() {
 local from="$1" to="$2" bin="$3" status="$4" count="$5"
 cut -f2- "$t/$from" | "$t/$bin" 61 60 > "$t/decisions"
 cmp "$t/decisions" <(zstd -dc "$status")
 paste "$t/$from" "$t/decisions" | awk -F '\t' '$3~/ KEEP$/{print $1 FS $2}' > "$t/$to"
 test "$(wc -l < "$t/$to")" -eq "$count"
}
stage initial s1 mom "$prev/moment.status.zst" 2193
stage s1 s2 iter "$prev/iter.status.zst" 1247
stage s2 s3 cap "$cap/c0_-2.status.zst" 1006
zstd -dc certificates.jsonl.zst > "$t/result.jsonl"
PYTHONPATH="$base:$compact" python3 "$shared/scripts/verify_lp.py" "$t/s3" "$t/result.jsonl"
