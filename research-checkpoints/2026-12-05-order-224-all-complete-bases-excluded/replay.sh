#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -I structural.py | diff - certificates/structural.txt
python3 -I population.py certificates/population.json | diff - certificates/populations.txt
