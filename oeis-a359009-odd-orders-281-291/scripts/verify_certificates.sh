#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c --quiet SHA256SUMS
python3 -B scripts/check_lean_literal_match.py
for n in 281 283 285 287 289 291; do
  python3 -B scripts/verify_odd_window_packet.py "certificates/odd$n-windows.json"
done
