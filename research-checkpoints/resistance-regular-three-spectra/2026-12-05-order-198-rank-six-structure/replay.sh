#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 scripts/check.py | cmp - CERTIFICATE.json
printf 'Order-198 rank-six structural bounds verified\n'
