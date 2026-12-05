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
python3 scripts/replay_slices.py "$t/directions.txt" > "$t/slices.txt"
diff -u certificates/slices.txt "$t/slices.txt"
python3 scripts/populations.py "$t/slices.txt" | diff - certificates/populations.txt
cat certificates/populations.txt
python3 scripts/orbits.py "$t/directions.txt" "$t/orbits.json" | diff - certificates/orbits.txt
python3 scripts/final.py "$t/orbits.json" certificates/farkas.json | tee "$t/final.txt"
diff -u certificates/final.txt "$t/final.txt"
