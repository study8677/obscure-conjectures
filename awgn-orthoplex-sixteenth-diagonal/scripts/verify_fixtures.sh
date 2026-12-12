#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
(cd certificates && sha256sum -c SHA256SUMS)
for check in budget upper; do
  tmp="$(mktemp)"
  python3 "scripts/check_$check.py" > "$tmp"
  diff -u "certificates/$check.txt" "$tmp"
  cat "$tmp"
  rm "$tmp"
done
for check in sole_coarse_frontier plane_pair_roles; do
  python3 "scripts/check_d16_$check.py" --verify "certificates/d16_$check.json"
done
python3 scripts/check_small_height_profiles.py --verify certificates/small_height_profiles.json
