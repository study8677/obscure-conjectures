#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash ../2026-12-05-order-204-root-one-equitable/replay.sh
python3 scripts/check.py | cmp certificates/COMPONENTS.json -
echo 'Order-204 root-one component count contradiction verified'
