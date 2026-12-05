#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
own="$(pwd)"
base="$own/../2026-12-05-order-192-first"
shared="$own/../2026-12-05-order-192-rank5-small-partitions"
compact="$own/../2026-12-05-order-192-degree29-first-batches"
mom="$own/../2026-12-05-order-192-rank5-dual-moment-counts"
iter="$own/../2026-12-05-order-192-rank5-dual-moment-fixed-point"
prev="$own/../2026-12-05-order-192-rank5-c1-negative-one-screens"
cap="$own/../2026-12-05-order-192-rank5-dual-moment-capacity"
sign="$own/../2026-12-05-order-192-rank5-dual-sign-class"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
for d in "$prev" "$sign";do (cd "$d";sha256sum -c ARCHIVE.sha256);done
g++ -O3 -std=c++17 "$base/gram_frames.cpp" -o "$t/gram"
g++ -O3 -std=c++17 "$shared/short_dual_conditional_keep.cpp" -o "$t/short"
g++ -O3 -std=c++17 "$mom/short_dual_moments.cpp" -o "$t/mom"
g++ -O3 -std=c++17 "$iter/short_dual_iter.cpp" -o "$t/iter"
g++ -O3 -std=c++17 "$cap/short_dual_capacity.cpp" -o "$t/cap"
g++ -O3 -std=c++17 "$sign/short_dual_signclass.cpp" -o "$t/sign"
"$t/gram" 192_21_22_5 1 1 -1 -1 2>"$t/g.log" | "$t/short" 61 60 keep 2>"$t/s.log" > "$t/initial"
grep -Eq 'bases 2517937$' "$t/g.log"
grep -Eq '^2517937 rows, 2345026 closed' "$t/s.log"
test "$(wc -l < "$t/initial")" -eq 172911
cut -f1 "$t/initial" | cmp - <(zstd -dc "$prev/retained-indices.txt.zst")
stage() {
 local from="$1" to="$2" bin="$3" status="$4" count="$5"
 cut -f2- "$t/$from" | "$t/$bin" 61 60 > "$t/decisions"
 cmp "$t/decisions" <(zstd -dc "$status")
 paste "$t/$from" "$t/decisions" | awk -F '\t' '$3~/ KEEP$/{print $1 FS $2}' > "$t/$to"
 test "$(wc -l < "$t/$to")" -eq "$count"
}
stage initial s1 mom "$prev/moment.status.zst" 36662
stage s1 s2 iter "$prev/iter.status.zst" 29738
stage s2 s3 cap "$prev/capacity.status.zst" 28589
stage s3 s4 sign "$prev/signclass.status.zst" 28303
root="$own/.."
prefix="$root/2026-12-05-order-192-rank5-c1-negative-one-lp-"
past=()
for word in first second third fourth fifth sixth;do
 (cd "${prefix}$word";sha256sum -c CHUNKS.sha256 >&2;cat cert-[0-9]*) | zstd -dc > "$t/prior-$word"
 past+=("$t/prior-$word")
done
(cd "$own";sha256sum -c CHUNKS.sha256 >&2;cat cert-[0-9]*) | zstd -dc > "$t/new"
python3 "$own/scripts/merge.py" "$t/s4" "${past[@]}" "$t/new" > "$t/results"
test "$(wc -l < "$t/results")" -eq 28303
PYTHONPATH="$base:$compact" python3 "$shared/scripts/verify_lp.py" "$t/s4" "$t/results"
