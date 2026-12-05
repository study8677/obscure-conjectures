#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
own="$(pwd)"
base="$own/../2026-12-05-order-192-first"
small="$own/../2026-12-05-order-192-rank5-small-partitions"
compact="$own/../2026-12-05-order-192-degree29-first-batches"
split="$own/../2026-12-05-order-192-rank5-secondpair-104"
mom="$own/../2026-12-05-order-192-rank5-dual-moment-counts"
iter="$own/../2026-12-05-order-192-rank5-dual-moment-fixed-point"
cap="$own/../2026-12-05-order-192-rank5-dual-moment-capacity"
sign="$own/../2026-12-05-order-192-rank5-dual-sign-class"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
sha256sum -c ARCHIVE.sha256
zstd -dc certificate.tar.zst | tar -x -C "$t"
cp "$base/gram_frames.cpp" "$t/gram_frames.cpp"
(cd "$t";patch -s < "$split/second-pair.patch")
g++ -O3 -std=c++17 "$t/gram_frames.cpp" -o "$t/gram"
g++ -O3 -std=c++17 "$small/short_dual_conditional_keep.cpp" -o "$t/short"
g++ -O3 -std=c++17 "$mom/short_dual_moments.cpp" -o "$t/moment"
g++ -O3 -std=c++17 "$iter/short_dual_iter.cpp" -o "$t/iter"
g++ -O3 -std=c++17 "$cap/short_dual_capacity.cpp" -o "$t/capacity"
g++ -O3 -std=c++17 "$sign/short_dual_signclass.cpp" -o "$t/signclass"
stage() {
 local bin="$1" expect="$2"
 cut -f2- "$t/current" | "$t/$bin" 61 60 > "$t/actual"
 cmp "$t/actual" "$t/$name.$bin"
 paste "$t/current" "$t/actual" | awk -F '\t' '$3~/ KEEP$/{print $1 FS $2}' > "$t/tmp"
 mv "$t/tmp" "$t/current"
 test "$(wc -l < "$t/current")" -eq "$expect"
}
while read -r name first total base_sur m i c s;do
 "$t/gram" 192_21_22_5 1 1 "$first" "$first" 4 4 2>"$t/gram.log" |
  "$t/short" 61 60 keep > "$t/current"
 grep -Eq "bases $total$" "$t/gram.log"
 test "$(wc -l < "$t/current")" -eq "$base_sur"
 stage moment "$m";stage iter "$i";stage capacity "$c";stage signclass "$s"
 PYTHONPATH="$base:$compact" python3 "$small/scripts/verify_lp.py" "$t/current" "$t/$name.jsonl"
done < "$t/COUNTS"
while read -r cut first second;do
 "$t/gram" 192_21_22_5 "$cut" "$cut" "$first" "$first" "$second" "$second" > "$t/current" 2>"$t/gram.log"
 grep -Eq 'bases 0$' "$t/gram.log"
 test ! -s "$t/current"
done < "$t/EMPTY"
