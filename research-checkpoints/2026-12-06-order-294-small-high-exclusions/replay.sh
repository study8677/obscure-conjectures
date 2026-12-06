#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
t=$(mktemp)
trap 'rm -f "$t"' EXIT
python3 scripts/check.py >"$t"
diff -u certificates/mixed.txt "$t"
test "$(grep -c '^EXCLUDED' "$t")" = 3
cat "$t"
