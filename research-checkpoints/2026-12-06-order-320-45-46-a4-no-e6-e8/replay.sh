#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1
t=$(mktemp)
trap 'rm -f "$t"' EXIT
python3 scripts/modes.py > "$t"
cmp certificates/replay.txt "$t"
cat "$t"
