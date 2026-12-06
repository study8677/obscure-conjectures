#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf -- "$t"' EXIT
PYTHONDONTWRITEBYTECODE=1 python3 scripts/verify.py certificates/separators.jsonl > "$t/open"
cmp certificates/open.txt "$t/open"
