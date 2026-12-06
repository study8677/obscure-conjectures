#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
ledger=${1:-../2026-12-06-order-294-25-26-cut-1954-first/certificates/hist.raw.gz}
python3 -B scripts/check.py "$ledger" certificates/input.sha256 certificates/duals.json
