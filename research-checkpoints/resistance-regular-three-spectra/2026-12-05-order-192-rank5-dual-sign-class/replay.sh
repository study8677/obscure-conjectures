#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
own="$(pwd)"
base="$own/../2026-12-05-order-192-first"
small="$own/../2026-12-05-order-192-rank5-small-partitions"
mom="$own/../2026-12-05-order-192-rank5-dual-moment-counts"
iter="$own/../2026-12-05-order-192-rank5-dual-moment-fixed-point"
cap="$own/../2026-12-05-order-192-rank5-dual-moment-capacity"
zero="$own/../2026-12-05-order-192-rank5-c1-zero-screens"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
sha256sum -c ARCHIVE.sha256
g++ -O3 -std=c++17 "$base/gram_frames.cpp" -o "$t/gram"
g++ -O3 -std=c++17 "$small/short_dual_conditional_keep.cpp" -o "$t/short"
g++ -O3 -std=c++17 "$mom/short_dual_moments.cpp" -o "$t/mom"
g++ -O3 -std=c++17 "$iter/short_dual_iter.cpp" -o "$t/iter"
g++ -O3 -std=c++17 "$cap/short_dual_capacity.cpp" -o "$t/cap"
g++ -O3 -std=c++17 "$own/short_dual_signclass.cpp" -o "$t/sign"
run() {
 local name="$1" cut="$2" val="$3" total="$4" n0="$5" closed="$6" checked="$7"
 "$t/gram" 192_21_22_5 "$cut" "$cut" "$val" "$val" 2>"$t/gram.log" |
  "$t/short" 61 60 keep | cut -f2- > "$t/$name.raw"
 grep -Eq "bases $total$" "$t/gram.log"
 test "$(wc -l < "$t/$name.raw")" -eq "$n0"
 for bin in mom iter cap;do
  "$t/$bin" 61 60 < "$t/$name.raw" > "$t/s"
  paste "$t/$name.raw" "$t/s" | awk -F '\t' '$2~/ KEEP$/{print $1}' > "$t/m"
  mv "$t/m" "$t/$name.raw"
 done
 cmp "$t/s" <(zstd -dc "$checked")
 "$t/sign" 61 60 < "$t/$name.raw" > "$t/$name.status"
 cmp "$t/$name.status" <(zstd -dc "$own/$name.status.zst")
 test "$(grep -c ' CLOSED$' "$t/$name.status")" -eq "$closed"
}
run c1_0 1 0 1298374 111193 262 "$zero/capacity.status.zst"
run c0_-1 0 -1 257645 8495 11 "$cap/c0_-1.status.zst"
python3 "$own/scripts/select_fixture.py" "$own/scripts/sample-indices.txt" "$t/c1_0.raw" "$t/c1_0.status" "$t/sample.rows" "$t/sample.out"
PYTHONPATH="$base" python3 "$own/scripts/fixture.py" "$t/sample.rows" "$t/sample.out"
