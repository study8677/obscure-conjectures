#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 scripts/check.py | cmp - CERTIFICATE.json
printf 'Rank-seven order-198 spectrum: exact root-slice and arithmetic certificate checks passed\n'
