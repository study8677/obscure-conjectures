#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT
export PYTHONDONTWRITEBYTECODE=1
{
  python3 scripts/revision32_data.py
  python3 scripts/exact_chord_triples.py 100
} > "$tmp"
diff -u certificates/even-through-100.txt "$tmp"
echo "40 displayed terms and 50 positive even orders matched."
