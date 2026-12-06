#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
python3 -I scripts/cut.py | diff - certificates/cut.txt
test "$(grep -c '^EXCLUDED$' certificates/cut.txt)" = 2
python3 -I scripts/deficit.py | diff - certificates/deficit.txt
c++ -O3 -std=c++17 scripts/gram.cpp -o "$t/gram"
"$t/gram" 248-66-67-2-50 0 2 -100000 100000 -100000 100000 -100000 100000 >"$t/grrows" 2>"$t/grlog"
test ! -s "$t/grrows"
diff -u certificates/gram.txt "$t/grlog"
echo 'Orders 246, 247, 248 excluded.'
