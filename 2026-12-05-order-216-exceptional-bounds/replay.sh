#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
out="$(mktemp)"
trap 'rm -f "$out"' EXIT
python3 scripts/check.py > "$out"
diff -u certificates/LATTICE.txt "$out"
echo "E6 and E8 lattice checks passed"
