#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 scripts/check.py | cmp - CERTIFICATE.json
printf 'Order 144: the degree 55/58 rank-one spectrum is excluded\n'
