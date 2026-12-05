#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 scripts/check.py | cmp CERTIFICATE.json -
echo 'Exact order-204 rank-five neighbor-budget certificate verified'
