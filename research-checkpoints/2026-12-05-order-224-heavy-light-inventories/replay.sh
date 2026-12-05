#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -I check.py | diff - certificates/inventories.txt
