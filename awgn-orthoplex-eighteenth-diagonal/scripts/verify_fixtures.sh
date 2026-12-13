#!/usr/bin/env sh
set -eu
root="$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
python3 "$root/scripts/check_profiles_d18.py" > "$tmp/profile-census.jsonl"
cmp "$tmp/profile-census.jsonl" "$root/certificates/finite-profile-census.jsonl"
python3 "$root/scripts/check_upper_d18.py" > "$tmp/upper.txt"
cmp "$tmp/upper.txt" "$root/certificates/upper-replay.txt"
for p in three_cover_aligned_round three_cover_recurrence three_cover_residual_bookkeeping two_tail_guard_bookkeeping; do
  python3 "$root/scripts/check_$p.py"
done
printf '%s\n' 'PASS: exact finite census, support bookkeeping and rational upper construction fixtures.'
