#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
p="$PWD"; t=$(mktemp -d); s=order210-final-k13-e8
trap 'rm -rf "$t"' EXIT
python3 scripts/hosts.py | cmp certificates/HOSTS.txt -
g++ -O3 -std=c++17 scripts/enum.cpp -o "$t/enum"
g++ -O3 -std=c++17 scripts/check.cpp -o "$t/check"
cd "$t"
python3 "$p/scripts/directions.py" >"$s-direction.in"
./enum <"$s-direction.in" >"$s-masks.out" 2>counts
test "$(wc -l <counts)" -eq "$(sed -n '29p' "$s-direction.in")"
python3 "$p/scripts/orbits.py" >"$s-orbits.out" 2>orbit-counts
cmp "$p/certificates/ORBIT-COUNTS.txt" orbit-counts
awk '{a+=$2;b+=$3}END{if(NR!=132||a!=878186||b!=22607)exit 1}' orbit-counts
python3 "$p/scripts/local-input.py" "$s" 15 | ./check >"$s-fast-local.out"
sha256sum -c "$p/certificates/RESULTS.sha256"
awk 'NF!=8||$8!=0{bad=1}END{if(NR!=22607||bad)exit 1}' "$s-fast-local.out"
echo 'Order-210 exceptional k=13 excluded; no exceptional component remains.'
