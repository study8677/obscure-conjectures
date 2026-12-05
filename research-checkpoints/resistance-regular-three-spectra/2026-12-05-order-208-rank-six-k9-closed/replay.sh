#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
p="$PWD"; t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
python3 scripts/ordinary.py | cmp certificates/ORDINARY.txt -
python3 scripts/order208-k9-e7-direction.py | cmp certificates/E7-DIRECTION.txt -
g++ -O3 -std=c++17 scripts/check.cpp -o "$t/check"
python3 scripts/order208-k9-e7-local.py | "$t/check" | cmp certificates/E7-LOCAL.txt -
python3 scripts/order208-k9-attach-input.py | "$t/check" | cmp certificates/ATTACHMENT.txt -
g++ -O3 -std=c++17 scripts/order208-k9-e8-enum.cpp -o "$t/enum"
cd "$t"
python3 "$p/scripts/order208-k9-e8-tight-input.py" >order208-k9-e8-tight.in
./enum <order208-k9-e8-tight.in >order208-k9-e8-tight-masks.out 2>counts
python3 "$p/scripts/order208-k9-e8-orbits.py" >order208-k9-e8-orbits.out 2>orbitcounts
cmp "$p/certificates/E8-ORBIT-COUNTS.txt" orbitcounts
awk '{n+=$2;m+=$3} END{if(NR!=100||n!=98198||m!=3714)exit 1}' orbitcounts
python3 "$p/scripts/order208-k9-e8-orbit-local.py" | ./check >order208-k9-e8-orbit-local.out
sha256sum -c "$p/certificates/E8.sha256"
awk 'NF!=8 || $8!=0 {bad=1} END{if(NR!=3714||bad)exit 1}' order208-k9-e8-orbit-local.out
echo 'All k=9 cases excluded.'
