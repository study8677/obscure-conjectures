#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
p="$PWD"; t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
python3 scripts/star.py | cmp certificates/STAR.txt -
g++ -O3 -std=c++17 scripts/directions.cpp -o "$t/directions"
g++ -O3 -std=c++17 scripts/assembly.cpp -o "$t/assembly"
cd "$t"
python3 "$p/scripts/roots.py" >order208-exceptional-components.in
./directions <order208-exceptional-components.in >directions-out 2>counts
cmp "$p/certificates/DIRECTION-COUNTS.txt" counts
cmp "$p/certificates/DIRECTIONS.txt" directions-out
./assembly <directions-out >assembly-out
cmp "$p/certificates/ASSEMBLY.txt" assembly-out
awk '$8==1{n++} $8==2{s++} END{if(NR!=152||n!=4||s!=1)exit 1}' assembly-out
echo 'Order-210 high-component census verified.'
