#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
own="$(pwd)"
base="$own/../2026-12-05-order-192-first"
small="$own/../2026-12-05-order-192-rank5-small-partitions"
compact="$own/../2026-12-05-order-192-degree29-first-batches"
mom="$own/../2026-12-05-order-192-rank5-dual-moment-counts"
iter="$own/../2026-12-05-order-192-rank5-dual-moment-fixed-point"
cap="$own/../2026-12-05-order-192-rank5-dual-moment-capacity"
sign="$own/../2026-12-05-order-192-rank5-dual-sign-class"
prev="$own/../2026-12-05-order-192-rank5-c0-negative-three-screens"
lp="$own/../2026-12-05-order-192-rank5-c0-negative-three-lp-first"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
(cd "$prev";sha256sum -c ARCHIVE.sha256)
sha256sum -c CHUNKS.sha256
read -r cut first n cl b mc m ic i cc c sc s < "$prev/COUNTS"
test "$cut" -eq 0 && test "$first" -eq -3 && test "$n" -eq 1305230 && test "$s" -eq 7019
g++ -O3 -std=c++17 "$base/gram_frames.cpp" -o "$t/gram"
g++ -O3 -std=c++17 "$small/short_dual_conditional_keep.cpp" -o "$t/short"
g++ -O3 -std=c++17 "$mom/short_dual_moments.cpp" -o "$t/moment"
g++ -O3 -std=c++17 "$iter/short_dual_iter.cpp" -o "$t/iter"
g++ -O3 -std=c++17 "$cap/short_dual_capacity.cpp" -o "$t/capacity"
g++ -O3 -std=c++17 "$sign/short_dual_signclass.cpp" -o "$t/signclass"
"$t/gram" 192_21_22_5 "$cut" "$cut" "$first" "$first" 2>"$t/g.log" |
 "$t/short" 61 60 keep 2>"$t/s.log" > "$t/current"
grep -Eq "bases $n$" "$t/g.log"
grep -Eq "^$n rows, $cl closed" "$t/s.log"
test "$(wc -l < "$t/current")" -eq "$b"
cut -f1 "$t/current" | cmp - <(zstd -dc "$prev/retained-indices.txt.zst")
stage() {
 local bin="$1" closed="$2" keep="$3"
 cut -f2- "$t/current" | "$t/$bin" 61 60 > "$t/status"
 cmp "$t/status" <(zstd -dc "$prev/$bin.status.zst")
 test "$(awk '$2=="CLOSED"{n++}END{print n+0}' "$t/status")" -eq "$closed"
 paste "$t/current" "$t/status" | awk -F '\t' '$3~/ KEEP$/{print $1 FS $2}' > "$t/next"
 test "$(wc -l < "$t/next")" -eq "$keep"
 mv "$t/next" "$t/current"
}
stage moment "$mc" "$m";stage iter "$ic" "$i";stage capacity "$cc" "$c";stage signclass "$sc" "$s"
(cd "$lp";sha256sum -c CHUNKS.sha256 >&2;cat cert-[0-9]*) | zstd -dc > "$t/result.jsonl"
test "$(wc -l < "$t/result.jsonl")" -eq 3750
cat cert-[0-9]* | zstd -dc >> "$t/result.jsonl"
test "$(wc -l < "$t/result.jsonl")" -eq 7019
PYTHONPATH="$base:$compact" python3 "$small/scripts/verify_lp.py" "$t/current" "$t/result.jsonl"
