#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
c++ -O3 -std=c++17 scripts/gram.cpp -o "$t/gram"
c++ -O3 -std=c++17 scripts/filter.cpp -o "$t/filter"
"$t/gram" 320-36-37-a4-H276 > "$t/raw" 2> "$t/gram.report"
"$t/filter" 36 37 4 30 40 276 < "$t/raw" > "$t/ret" 2> "$t/filter.report"
cat certificates/witnesses.xz.part* > "$t/witnesses.xz"
split -l 256 "$t/ret" "$t/bases."
xz -dc "$t/witnesses.xz" | split -l 256 - "$t/witness."
jobs=()
for f in "$t"/bases.*; do
    key=${f##*.}
    xz -c "$t/witness.$key" > "$t/proof.$key.xz"
    python3 scripts/verify.py 320-36-37-a4-H276 verify "$t/proof.$key.xz" < "$f" > "$t/report.$key" &
    jobs+=("$!")
done
for job in "${jobs[@]}"; do wait "$job"; done
python3 scripts/count.py "$t"/report.* > "$t/exact.report"
{ (cd "$t" && sha256sum raw ret); cat "$t/gram.report" "$t/filter.report" "$t/exact.report"; } > "$t/report"
if [[ $# -eq 0 ]]; then cmp certificates/replay.txt "$t/report"; fi
cat "$t/report"
