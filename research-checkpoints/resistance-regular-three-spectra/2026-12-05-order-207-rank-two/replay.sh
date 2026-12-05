#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t=$(mktemp -d);trap 'rm -r -- "$t"' EXIT
g++ -O3 -std=c++17 -Werror=aggressive-loop-optimizations scripts/gram.cpp -o "$t/gram"
"$t/gram" 207_56_58_2 >"$t/rows"
cmp "$t/rows" certificates/BASES.txt
PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=../2026-12-05-integral-audit-through149/scripts \
 python3 scripts/check.py certificates/TAIL.jsonl <"$t/rows"
