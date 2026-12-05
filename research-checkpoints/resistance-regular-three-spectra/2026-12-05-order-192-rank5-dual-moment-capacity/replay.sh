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
g++ -O3 -std=c++17 "$base/gram_frames.cpp" -o "$t/gram"
g++ -O3 -std=c++17 "$shared/short_dual_conditional_keep.cpp" -o "$t/short"
g++ -O3 -std=c++17 "$mom/short_dual_moments.cpp" -o "$t/mom"
g++ -O3 -std=c++17 "$iter/short_dual_iter.cpp" -o "$t/iter"
g++ -O3 -std=c++17 "$own/short_dual_capacity.cpp" -o "$t/cap"
run() {
 local name="$1" cut="$2" val="$3" total="$4" rows="$5" niter="$6" ncap="$7" closed="$8"
 "$t/gram" 192_21_22_5 "$cut" "$cut" "$val" "$val" 2>"$t/gram.log" |
  "$t/short" 61 60 keep | cut -f2- > "$t/$name.raw"
 grep -Eq "bases $total$" "$t/gram.log"
 test "$(wc -l < "$t/$name.raw")" -eq "$rows"
 "$t/mom" 61 60 < "$t/$name.raw" > "$t/$name.mom"
 paste "$t/$name.raw" "$t/$name.mom" | awk -F '\t' '$2~/ KEEP$/{print $1}' > "$t/$name.iter"
 test "$(wc -l < "$t/$name.iter")" -eq "$niter"
 "$t/iter" 61 60 < "$t/$name.iter" > "$t/$name.mid"
 paste "$t/$name.iter" "$t/$name.mid" | awk -F '\t' '$2~/ KEEP$/{print $1}' > "$t/$name.rows"
 test "$(wc -l < "$t/$name.rows")" -eq "$ncap"
 "$t/cap" 61 60 < "$t/$name.rows" > "$t/$name.out"
 cmp "$t/$name.out" <(zstd -dc "$own/$name.status.zst")
 test "$(grep -c ' CLOSED$' "$t/$name.out")" -eq "$closed"
}
run c1_1 1 1 489283 23943 6270 5007 190
run c0_-1 0 -1 257645 8495 3674 3110 110
run c0_-2 0 -2 699963 17900 2193 1247 241
python3 "$own/scripts/select_fixture.py" "$own/scripts/sample-indices.txt" "$t/c1_1.rows" "$t/c1_1.out" "$t/sample.rows" "$t/sample.out"
PYTHONPATH="$base" python3 "$own/scripts/fixture.py" "$t/sample.rows" "$t/sample.out"
