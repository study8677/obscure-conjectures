#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
t=$(mktemp)
trap 'rm -f "$t"' EXIT
python3 scripts/check.py certificates/separator.json certificates/prior-open.txt > "$t"
cmp certificates/replay.txt "$t"
cat "$t"
