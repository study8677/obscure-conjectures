#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
f="$(mktemp)"
trap 'rm -f "$f"' EXIT
python3 scripts/check.py >"$f"
diff -u certificates/COUNTS.txt "$f"
echo "All three rank-two spectra excluded"
