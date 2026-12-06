#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
p=$(mktemp -d)
trap 'rm -rf "$p"' EXIT
python3 -B scripts/weyl_centers.py > "$p/centers"
diff -u certificates/center-orbits.txt "$p/centers"
{ printf '8\n'; tail -n +3 "$p/centers"; } > "$p/nonroot"
c++ -O3 -std=c++17 scripts/e8.cpp -o "$p/census"
c++ -O3 -std=c++17 scripts/norm2-star-orbits.cpp -o "$p/stars"
c++ -O3 -std=c++17 scripts/local-residual.cpp -o "$p/residual"
"$p/census" <"$p/nonroot" >"$p/roster" 2>"$p/norms"
diff -u certificates/nonroot.stats "$p/norms"
python3 -B scripts/check.py "$p/roster" certificates
"$p/stars" >"$p/star-roster" 2>"$p/star-norms"
diff -u certificates/norm2-star-orbits.stats "$p/star-norms"
"$p/residual" <"$p/star-roster" >"$p/local"
diff -u certificates/norm2-local-results.txt "$p/local"
test "$(grep -c 'closed$' "$p/local")" -eq 94
printf 'All 94 root-center local configurations excluded.\n'
