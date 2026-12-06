#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
python3 -BS scripts/check.py | diff -u certificates/replay.txt -
cat certificates/replay.txt
