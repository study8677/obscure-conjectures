#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -I mixed_cut.py | diff - certificates/mixed_cut.txt
