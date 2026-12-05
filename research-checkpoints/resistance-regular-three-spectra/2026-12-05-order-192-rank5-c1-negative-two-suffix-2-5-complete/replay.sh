#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
own="$PWD"
root="$own/.."
base="$root/2026-12-05-order-192-first"
small="$root/2026-12-05-order-192-rank5-small-partitions"
compact="$root/2026-12-05-order-192-degree29-first-batches"
mom="$root/2026-12-05-order-192-rank5-dual-moment-counts"
iter="$root/2026-12-05-order-192-rank5-dual-moment-fixed-point"
cap="$root/2026-12-05-order-192-rank5-dual-moment-capacity"
sign="$root/2026-12-05-order-192-rank5-dual-sign-class"
screen="$own"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
(cd "$screen";sha256sum -c ARCHIVE.sha256)
sha256sum -c CHUNKS.sha256
read -r cut first lo hi n cl b mc m ic i cc c sc s < "$screen/COUNTS"
python3 scripts/make_pair_reference.py "$base/gram_frames.cpp" "$t/gram-pair.cpp"
g++ -O3 -std=c++17 "$t/gram-pair.cpp" -o "$t/gram"
g++ -O3 -std=c++17 "$small/short_dual_conditional_keep.cpp" -o "$t/short"
g++ -O3 -std=c++17 "$mom/short_dual_moments.cpp" -o "$t/moment"
g++ -O3 -std=c++17 "$iter/short_dual_iter.cpp" -o "$t/iter"
g++ -O3 -std=c++17 "$cap/short_dual_capacity.cpp" -o "$t/capacity"
g++ -O3 -std=c++17 "$sign/short_dual_signclass.cpp" -o "$t/signclass"
"$t/gram" 192_21_22_5 "$cut" "$cut" "$first" "$first" "$lo" "$hi" 2>"$t/g.log" |
 "$t/short" 61 60 keep 2>"$t/s.log" > "$t/current"
grep -Eq "bases $n$" "$t/g.log"
grep -Eq "^$n rows, $cl closed" "$t/s.log"
test "$(wc -l < "$t/current")" -eq "$b"
cut -f1 "$t/current" | cmp - <(zstd -dc "$screen/retained-indices.txt.zst")
stage() {
 local bin="$1" closed="$2" keep="$3"
 cut -f2- "$t/current" | "$t/$bin" 61 60 > "$t/status"
 cmp "$t/status" <(zstd -dc "$screen/$bin.status.zst")
 test "$(awk '$2=="CLOSED"{n++}END{print n+0}' "$t/status")" -eq "$closed"
 paste "$t/current" "$t/status" | awk -F '\t' '$3~/ KEEP$/{print $1 FS $2}' > "$t/next"
 test "$(wc -l < "$t/next")" -eq "$keep"
 mv "$t/next" "$t/current"
}
stage moment "$mc" "$m";stage iter "$ic" "$i";stage capacity "$cc" "$c";stage signclass "$sc" "$s"
cat cert-[0-9]* | zstd -dc > "$t/certs"
test "$(wc -l < "$t/certs")" -eq "$s"
PYTHONPATH="$base:$compact" python3 "$small/scripts/verify_lp.py" "$t/current" "$t/certs"
