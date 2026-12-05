#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
own="$PWD"
root="$own/.."
src="$root/2026-12-05-order-192-first"
fast="$root/2026-12-05-order-192-rank5-gram-prefix-intervals"
small="$root/2026-12-05-order-192-rank5-small-partitions"
compact="$root/2026-12-05-order-192-degree29-first-batches"
mom="$root/2026-12-05-order-192-rank5-dual-moment-counts"
iter="$root/2026-12-05-order-192-rank5-dual-moment-fixed-point"
cap="$root/2026-12-05-order-192-rank5-dual-moment-capacity"
sign="$root/2026-12-05-order-192-rank5-dual-sign-class"
suffix="$root/2026-12-05-order-192-rank5-c1-negative-four-suffix-1-5-complete"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
sha256sum -c ARCHIVE.sha256
sha256sum -c CHUNKS.sha256
read -r cut first lo hi n cl b mc m ic i cc c sc s < COUNTS
python3 "$fast/scripts/make_gram_prefix.py" "$src/gram_frames.cpp" "$t/gram.cpp" --pair-ranges
g++ -std=c++17 -O3 "$t/gram.cpp" -o "$t/gram"
g++ -std=c++17 -O3 "$small/short_dual_conditional_keep.cpp" -o "$t/short"
g++ -std=c++17 -O3 "$mom/short_dual_moments.cpp" -o "$t/moment"
g++ -std=c++17 -O3 "$iter/short_dual_iter.cpp" -o "$t/iter"
g++ -std=c++17 -O3 "$cap/short_dual_capacity.cpp" -o "$t/capacity"
g++ -std=c++17 -O3 "$sign/short_dual_signclass.cpp" -o "$t/signclass"
"$t/gram" 192_21_22_5 "$cut" "$cut" "$first" "$first" "$lo" "$hi" 2>"$t/g.log" |
 "$t/short" 61 60 keep 2>"$t/s.log" > "$t/current"
grep -Eq "bases $n$" "$t/g.log"
grep -Eq "^$n rows, $cl closed" "$t/s.log"
test "$(wc -l < "$t/current")" -eq "$b"
test "$(sha256sum "$t/current" | cut -d' ' -f1)" = "$(cat RETAINED.sha256)"
cut -f1 "$t/current" | cmp - <(zstd -dc retained-indices.txt.zst)
stage() {
 local bin="$1" closed="$2" keep="$3"
 cut -f2- "$t/current" | "$t/$bin" 61 60 > "$t/status"
 cmp "$t/status" <(zstd -dc "$bin.status.zst")
 test "$(awk '$2=="CLOSED"{v++} END{print v+0}' "$t/status")" -eq "$closed"
 paste "$t/current" "$t/status" | awk -F '\t' '$3~/ KEEP$/{print $1 FS $2}' > "$t/next"
 test "$(wc -l < "$t/next")" -eq "$keep"
 mv "$t/next" "$t/current"
}
stage moment "$mc" "$m";stage iter "$ic" "$i"
stage capacity "$cc" "$c";stage signclass "$sc" "$s"
a="$root/2026-12-05-order-192-rank5-c1-negative-four-prefix-lp-first"
b="$root/2026-12-05-order-192-rank5-c1-negative-four-prefix-lp-complete"
for dir in "$a" "$b" "$own"; do
 (cd "$dir";sha256sum -c CHUNKS.sha256 >&2;cat cert-[0-9]*) | zstd -dc > "$t/${dir##*/}.jsonl"
done
python3 scripts/merge.py "$t/current" "$t/"*.jsonl > "$t/results"
test "$(wc -l < "$t/results")" -eq "$s"
PYTHONPATH="$src:$compact" python3 "$small/scripts/verify_lp.py" "$t/current" "$t/results"
bash "$suffix/replay.sh"
