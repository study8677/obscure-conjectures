#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 scripts/check.py | cmp - CERTIFICATE.json
printf 'Order 144: both zero-support rank-two spectra excluded\n'
