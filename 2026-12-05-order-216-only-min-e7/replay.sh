#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
p="$(mktemp -d)"
trap 'rm -rf "$p"' EXIT
python3 scripts/roots.py >"$p/roots"
python3 scripts/directions.py 10 16 <"$p/roots" >"$p/directions"
python3 scripts/centers.py <"$p/roots" >"$p/centers"
python3 scripts/profiles.py <"$p/roots" >"$p/profiles"
c++ -std=c++17 -O2 scripts/sweep.cpp -o "$p/sweep"
"$p/sweep" "$p/roots" "$p/centers" "$p/profiles" <"$p/directions" >"$p/out"
python3 scripts/exclude24.py <"$p/roots" >>"$p/out"
diff -u certificates/CENSUS.txt "$p/out"
printf "E7 census and size-24 exclusion passed\n"
