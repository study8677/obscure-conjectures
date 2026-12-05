#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 scripts/check.py | cmp - CERTIFICATE.json
printf 'Exact rank-five pair-floor inequalities check\n'
