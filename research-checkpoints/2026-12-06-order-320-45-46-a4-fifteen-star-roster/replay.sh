#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
python3 -BS scripts/roster.py | diff -u certificates/roster.txt -
head -1 certificates/roster.txt
