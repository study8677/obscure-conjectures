#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
python3 -BS scripts/check.py | diff -u certificates/replay.txt -
tail -1 certificates/replay.txt
