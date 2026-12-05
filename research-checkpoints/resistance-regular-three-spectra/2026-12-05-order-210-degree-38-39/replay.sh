#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 scripts/verify.py | cmp certificates/VERIFIED.txt -
echo 'Order-210 degree-38/39 spectrum excluded.'
