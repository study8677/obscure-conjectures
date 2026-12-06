#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
python3 scripts/hosts.py | diff - certificates/hosts.txt
python3 scripts/regular7.py | diff - certificates/regular7.txt
python3 scripts/roots.py 7 | python3 scripts/directions.py 12 16 > "$t/directions.txt"
diff -u certificates/directions.txt "$t/directions.txt"
python3 scripts/orbits240.py "$t/directions.txt" "$t/orbits.json" | diff - certificates/orbits.txt
python3 scripts/e7.py "$t/orbits.json" certificates/e7-farkas.json | diff - certificates/e7.txt
cat certificates/e7.txt certificates/hosts.txt
