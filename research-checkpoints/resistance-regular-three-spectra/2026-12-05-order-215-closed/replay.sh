#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
python3 scripts/verify.py | cmp certificates/RESULTS.txt -
cat certificates/RESULTS.txt
