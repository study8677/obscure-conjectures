#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
python3 scripts/ordinary.py | diff - certificates/ordinary.txt
python3 scripts/attached.py | diff - certificates/attached.txt
python3 scripts/roots.py 7 | python3 scripts/directions.py 12 16 > "$t/directions.txt"
diff -u certificates/directions.txt "$t/directions.txt"
python3 scripts/orbits.py "$t/directions.txt" "$t/orbits.json" | diff - certificates/orbits.txt
python3 scripts/e7.py "$t/orbits.json" | diff - certificates/e7.txt
cat certificates/e7.txt certificates/attached.txt certificates/ordinary.txt
