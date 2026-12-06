#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
python3 scripts/modes.py | diff - certificates/modes.txt
python3 scripts/roots.py 7 | python3 scripts/directions.py 12 16 > "$t/directions.txt"
diff -u certificates/directions.txt "$t/directions.txt"
python3 scripts/orbits240.py "$t/directions.txt" "$t/orbits.json" | diff - certificates/orbits.txt
python3 scripts/exceptional.py "$t/orbits.json" | tee "$t/exceptional.txt"
diff -u certificates/exceptional.txt "$t/exceptional.txt"
