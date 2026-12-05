#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
p="$PWD"; t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
python3 scripts/ordinary.py | cmp certificates/ORDINARY.txt -
g++ -O3 -std=c++17 scripts/enum.cpp -o "$t/enum"
cd "$t"
for k in 1 3 5;do
 m=$((28-k)); E=$(((477-k)/2-15*k)); s=order210-final-k$k-e8
 python3 "$p/scripts/directions.py" "$m" "$E" >"$s-direction.in"
 ./enum "$m" <"$s-direction.in" >"$s-masks.out" 2>"$s-direction-counts"
 test "$(wc -l <"$s-direction-counts")" -eq "$(sed -n '29p' "$s-direction.in")"
 python3 "$p/scripts/local.py" "$k"
done >result
cmp "$p/certificates/E8.txt" result
awk 'NF!=5 || $5!=0 {bad=1} END{if(NR!=3||bad)exit 1}' result
k=7; m=21; E=130; s=order210-final-k7-e8
g++ -O3 -std=c++17 "$p/scripts/$s-local.cpp" -o "$t/check"
python3 "$p/scripts/directions.py" "$m" "$E" >"$s-direction.in"
./enum "$m" <"$s-direction.in" >"$s-masks.out" 2>"$s-direction-counts"
test "$(wc -l <"$s-direction-counts")" -eq "$(sed -n '29p' "$s-direction.in")"
python3 "$p/scripts/$s-orbits.py" >"$s-orbits.out" 2>orbit-counts
cmp "$p/certificates/E8-K7-COUNTS.txt" orbit-counts
awk '{a+=$2;b+=$3}END{if(NR!=155||a!=47859||b!=2552)exit 1}' orbit-counts
python3 "$p/scripts/$s-orbit-local.py" | ./check >"$s-orbit-local.out"
sha256sum -c "$p/certificates/E8-K7.sha256"
awk 'NF!=8 || $8!=0 {bad=1} END{if(NR!=2552||bad)exit 1}' "$s-orbit-local.out"
k=9; m=19; E=108; s=order210-final-k9-e8
g++ -O3 -std=c++17 "$p/scripts/$s-local.cpp" -o "$t/check"
python3 "$p/scripts/directions.py" "$m" "$E" >"$s-direction.in"
./enum "$m" <"$s-direction.in" >"$s-masks.out" 2>"$s-direction-counts"
test "$(wc -l <"$s-direction-counts")" -eq "$(sed -n '29p' "$s-direction.in")"
python3 "$p/scripts/$s-orbits.py" >"$s-orbits.out" 2>orbit-counts
cmp "$p/certificates/E8-K9-COUNTS.txt" orbit-counts
awk '{a+=$2;b+=$3}END{if(NR!=133||a!=80398||b!=3625)exit 1}' orbit-counts
python3 "$p/scripts/$s-orbit-local.py" | ./check >"$s-orbit-local.out"
sha256sum -c "$p/certificates/E8-K9.sha256"
awk 'NF!=8 || $8!=0 {bad=1} END{if(NR!=3625||bad)exit 1}' "$s-orbit-local.out"
echo 'Order-210 k=1,3,5,7,9 excluded; k=11 generalized-line impossible.'
