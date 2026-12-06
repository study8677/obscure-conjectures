#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
python3 -B scripts/check.py certificates/positive-capacity.json
case "${1-}" in
  "") ;;
  --with-inventory) ../2026-12-06-order-294-unrestricted-q-cap25/replay.sh ;;
  *) exit 2 ;;
esac
