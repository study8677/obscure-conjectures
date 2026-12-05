#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
c++ -O3 -std=c++17 gram.cpp -o "$tmp/gram"
c++ -O3 -std=c++17 filter.cpp -o "$tmp/filter"
cat certificates/moment.xz.* > "$tmp/moment.xz"
"$tmp/gram" 225-27-root6 2>"$tmp/gram.txt" | "$tmp/filter" 225-27-root6 2>"$tmp/filter.txt" | python3 verify.py 225-27-root6 verify "$tmp/moment.xz" | tee "$tmp/verified.txt"
diff -u certificates/gram.txt "$tmp/gram.txt"
diff -u certificates/filter.txt "$tmp/filter.txt"
grep -Ex 'bases=8264; exact exclusions=8264; residual=0; branch nodes=[0-9]+' "$tmp/verified.txt"
