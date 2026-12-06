#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
python3 scripts/centers.py |diff - certificates/centers.txt
python3 scripts/hosts.py |diff - certificates/hosts.txt
grep -xq EXCLUDED certificates/hosts.txt
echo 'Order-288 high-population-32 spectrum excluded.'
