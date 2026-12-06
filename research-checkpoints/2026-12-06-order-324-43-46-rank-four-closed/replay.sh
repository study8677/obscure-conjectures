#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
here=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for name in bases mod power directions compatible pair-table; do
 c++ -O3 -std=c++20 "scripts/$name.cpp" -o "$tmp/$name"
done
cd "$tmp"
./bases 324-43-46-r4 0 0 2>bases.summary |
 ./mod 92 232 3780 2>mod.summary |
 ./power 92 232 3780 2>power.summary |
 ./directions 92 232 3780 2>directions.summary >types.txt
./compatible <types.txt >compatible.txt 2>compatible.summary
cat bases.summary mod.summary power.summary directions.summary compatible.summary | diff -u "$here/certificates/basis.summary" -
sha256sum -c "$here/certificates/screen.sha256"
./pair-table >pair-table.txt
python3 -BS "$here/scripts/independent-pair.py" pair-table.txt types.txt | diff -u "$here/certificates/pair-check.txt" -
cat "$here/certificates/basis.summary" "$here/certificates/pair-check.txt"
python3 -BS "$here/scripts/check.py" compatible.txt
