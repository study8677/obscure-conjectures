#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
python3 scripts/host_bounds.py | diff - certificates/host-input.txt
python3 scripts/code_bounds.py | diff - certificates/code-input.txt
python3 -B scripts/check.py | diff - certificates/no-attached.txt
tail -1 certificates/no-attached.txt
