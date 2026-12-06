#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
c++ -O3 -std=c++17 scripts/gram.cpp -o "$t/gram"
c++ -O3 -std=c++17 scripts/filter.cpp -o "$t/filter"
"$t/gram" 320-36-37-a2-H290 0 0 -6 -6 -100 100 -100 100 17194 > "$t/raw" 2>"$t/g"
"$t/filter" 36 37 2 32 40 290 < "$t/raw" > "$t/ret" 2>"$t/f"
test "$(wc -l < "$t/raw")" -eq 17194
test "$(wc -l < "$t/ret")" -eq 8192
test "$(tail -1 "$t/ret" | cut -d' ' -f1)" -eq 17194
cat certificates/witnesses.xz.part* > "$t/witnesses.xz"
sed -n '4097,8192p' "$t/ret" | split -l 128 - "$t/bases."
xz -dc "$t/witnesses.xz" | split -l 128 - "$t/witness."
jobs=()
for f in "$t"/bases.*; do
  key=$(basename "$f" | cut -d. -f2)
  xz -c "$t/witness.$key" > "$t/proof.$key.xz"
  python3 scripts/verify.py 320-36-37-a2-H290 verify "$t/proof.$key.xz" < "$f" > "$t/report.$key" &
  jobs+=("$!")
  if (( ${#jobs[@]} == 8 )); then
    for job in "${jobs[@]}"; do wait "$job"; done
    jobs=()
  fi
done
for job in "${jobs[@]}"; do wait "$job"; done
python3 scripts/count.py "$t"/report.* > "$t/exact"
{
 (cd "$t" && sha256sum raw ret)
 cat "$t/g" "$t/f" "$t/exact"
} >"$t/report"
if [[ $# -eq 0 ]]; then cmp certificates/replay.txt "$t/report"; fi
cat "$t/report"
