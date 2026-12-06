#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
for x in ordinary twohost; do python3 -I "scripts/$x.py" | diff - "certificates/$x.txt"; done
echo 'Order-256 degree-37/38 row excluded.'
