#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
out="$(mktemp)"
trap 'rm -f "$out"' EXIT
for s in check_ninth_rank_reduction verify_eighth_regular_multistage_reblend verify_eighth_high_codimension_census verify_general_stereographic_upper; do
  python3 "scripts/$s.py" > "$out"
  diff -u "certificates/$s.txt" "$out"
done
echo "PASS: four exact fixture outputs match the committed certificates."
