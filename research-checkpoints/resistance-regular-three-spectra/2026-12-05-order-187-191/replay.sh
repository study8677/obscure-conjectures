#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONPATH="$(pwd)/../2026-12-05-order-180-186/replay"
d="$(mktemp -d)"
trap 'rm -rf "$d"' EXIT
python3 verify_no_order187.py | diff -u NO_ORDER187_CERT.json -
for spec in spectral_candidates spectrum_by_degree_counts gram_frames; do
 g++ -O3 -std=c++17 "$PYTHONPATH/$spec.cpp" -o "$d/$spec"
done
"$d/spectral_candidates" 187 191 > "$d/spectrum1"
"$d/spectrum_by_degree_counts" 187 191 > "$d/spectrum2"
cmp <(grep -E '^(order|survivor) ' "$d/spectrum1" | sort) <(grep -E '^(order|survivor) ' "$d/spectrum2" | sort)
python3 check_187_191_spectra.py "$d/spectrum1" RANK_CASES.list
while read -r c; do
 "$d/gram_frames" "$c" > "$d/input"
 python3 "$PYTHONPATH/certify_frames.py" "$c" "$d/input" verify "REPLAY_$c.jsonl"
 ! grep -q '"OPEN"' "REPLAY_$c.jsonl"
done < RANK_CASES.list
echo 'PASS: both spectral screens and exact certificates for 187–191.'
