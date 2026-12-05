#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
p="$PWD"; t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
python3 scripts/line.py | cmp certificates/LINE.txt -
python3 scripts/assembly.py | cmp certificates/ASSEMBLY.txt -
g++ -O3 -std=c++17 scripts/directions.cpp -o "$t/directions"
g++ -O3 -std=c++17 scripts/clique.cpp -o "$t/clique"
cd "$t"
python3 "$p/scripts/roots.py" >order208-exceptional-components.in
./directions <order208-exceptional-components.in >directions.txt 2>counts
cmp "$p/certificates/DIRECTIONS.txt" directions.txt
cmp "$p/certificates/DIRECTION-COUNTS.txt" counts
./clique <directions.txt >cliques.txt
cmp "$p/certificates/CLIQUES.txt" cliques.txt
awk 'NF!=7 || $1!="stat" || $7!=0 {bad=1} END{if(NR!=20||bad)exit 1}' cliques.txt
echo 'Order 208 excluded.'
