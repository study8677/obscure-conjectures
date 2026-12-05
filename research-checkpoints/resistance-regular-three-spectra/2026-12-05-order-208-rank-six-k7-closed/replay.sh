#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
p="$PWD"; t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
g++ -O3 -std=c++17 scripts/check.cpp -o "$t/check"
g++ -O3 -std=c++17 scripts/order208-k7-e8-enum.cpp -o "$t/enum"
python3 scripts/ordinary-arithmetic.py | cmp certificates/ARITHMETIC.txt -
cd "$t"
python3 "$p/scripts/order208-k7-e8-input.py" >order208-k7-e8.in
./enum <order208-k7-e8.in >order208-k7-e8-masks.out 2>directions
cmp "$p/certificates/DIRECTIONS.txt" directions
python3 "$p/scripts/order208-k7-e8-local.py" >cases
./check <cases >order208-k7-e8-local.out
sha256sum -c "$p/certificates/E8.sha256"
awk 'NF!=8 || $8!=0 {bad=1} END{if(NR!=1310||bad)exit 1}' order208-k7-e8-local.out
python3 "$p/scripts/order208-k7-line-input.py" >ordinary
./check <ordinary >ordinary.out
cmp "$p/certificates/ORDINARY.txt" ordinary.out
awk 'NF!=8 || $8!=0 {bad=1} END{if(NR!=2 || bad)exit 1}' ordinary.out
echo 'All k=7 cases excluded.'
