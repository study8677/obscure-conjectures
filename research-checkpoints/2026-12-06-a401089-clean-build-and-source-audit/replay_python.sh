#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -BS scripts/extract_verified_sources.py "$tmp/src"
for program in count_exact check_odd_cardinality check_even_partition check_generic_orbit_cardinality check_direct_corners; do
   python3 -BS "$tmp/src/scripts/$program.py"
done >"$tmp/python.log"
python3 -BS scripts/summarize_python.py "$tmp/python.log" | diff -u certificates/python-counts.json -
echo 'Five finite exact replay drivers reproduced the certificate.'
