#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 scripts/check.py | cmp CERTIFICATE.json -
printf 'Exact order-200 rank-five root-slice and triangle certificate verified\n'
