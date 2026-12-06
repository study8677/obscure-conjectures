#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
if [[ $# -eq 1 ]]; then
  cp -- "$1" "$tmp/survivors"
else
  c++ -O2 -std=c++17 scripts/gram.cpp -o "$tmp/gram"
  c++ -O2 -std=c++17 scripts/filter.cpp -o "$tmp/filter"
  "$tmp/gram" 315-39-40-a8 3 4 | "$tmp/filter" > "$tmp/survivors"
fi
sha256sum "$tmp/survivors" | cut -d' ' -f1 > "$tmp/hash"
cmp "$tmp/hash" certificates/retained.sha256
test "$(wc -l < "$tmp/survivors")" -eq 37500
pids=()
i=11777
for q in a b c d; do
  sed -n "${i},$((i+1023))p" "$tmp/survivors" > "$tmp/$q.bases"
  i=$((i+1024))
  cat certificates/"$q".part* > "$tmp/$q.gz"
  python3 scripts/verify.py 315-39-40-a8 verify "$tmp/$q.gz" < "$tmp/$q.bases" > "$tmp/$q.result" &
  pids+=("$!")
done
for pid in "${pids[@]}"; do wait "$pid"; done
cat "$tmp/a.result" "$tmp/b.result" "$tmp/c.result" "$tmp/d.result" > "$tmp/result"
python3 scripts/coverage.py "$tmp" certificates/remaining.txt >> "$tmp/result"
cmp certificates/replay.txt "$tmp/result"
cat "$tmp/result"
