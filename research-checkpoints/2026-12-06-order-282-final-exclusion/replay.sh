#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
T="$(mktemp)"
trap 'rm -f "$T"' EXIT
python3 scripts/check.py > "$T"
diff -u certificates/arithmetic.txt "$T"
cat "$T"
