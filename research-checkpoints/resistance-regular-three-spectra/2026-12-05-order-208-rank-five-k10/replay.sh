#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 scripts/verify.py | cmp certificates/VERIFIED.txt -
echo 'Order-208 degree-30 floor and generalized-line exclusions verified.'
