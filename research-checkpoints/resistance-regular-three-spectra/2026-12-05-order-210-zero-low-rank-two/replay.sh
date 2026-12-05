#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 scripts/profiles.py | cmp certificates/PROFILE.txt -
python3 scripts/certified_bounds.py | cmp certificates/BOUNDS.txt -
echo 'Both order-210 rank-two candidates excluded.'
