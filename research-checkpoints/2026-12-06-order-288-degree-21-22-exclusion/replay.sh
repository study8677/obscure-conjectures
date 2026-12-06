#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
c++ -O3 -std=c++17 scripts/roots.cpp -o "$t/roots"
"$t/roots" >"$t/exceptional"
diff -u certificates/exceptional.txt "$t/exceptional"
test "$(grep -c '^COMP ' "$t/exceptional" || true)" = 0
python3 scripts/ordinary.py |diff - certificates/ordinary.txt
python3 scripts/ordinary.py --bipartite |diff - certificates/bipartite.txt
python3 scripts/cliques.py | tee "$t/cliques"
diff -u certificates/cliques.txt "$t/cliques"
grep -xq EXCLUDED "$t/cliques"
