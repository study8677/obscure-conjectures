#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
cd -- "$(dirname -- "$0")"
python3 scripts/inventory.py | diff - certificates/inventory.txt
python3 scripts/four_hosts.py | diff - certificates/four-hosts.txt
cat certificates/four-hosts.txt
