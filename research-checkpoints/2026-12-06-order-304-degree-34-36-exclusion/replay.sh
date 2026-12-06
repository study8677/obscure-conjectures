#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
t=$(mktemp)
trap 'rm -f "$t"' EXIT
python3 scripts/check.py >"$t"
diff -u certificates/cuts.txt "$t"
test "$(grep -c '^EXCLUDED$' "$t")" = 1
tail -4 "$t"
