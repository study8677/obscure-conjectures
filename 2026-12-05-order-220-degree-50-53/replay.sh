#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
f="$(mktemp)"
trap 'rm -f "$f"' EXIT
python3 scripts/check.py >"$f"
diff -u certificates/CHECK.txt "$f"
echo "Order 220 degree 50/53 excluded"
