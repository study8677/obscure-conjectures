#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
p="$PWD"; t=$(mktemp -d);trap 'rm -rf "$t"' EXIT
g++ -O3 -std=c++17 scripts/assemble.cpp -o "$t/assemble"
cd "$t"
python3 "$p/scripts/roots_input.py" >roots.in
python3 "$p/scripts/profiles.py" <roots.in >profiles.out
python3 "$p/scripts/directions.py" <roots.in >directions.txt 2>stats
cmp "$p/certificates/DIRECTIONS.txt" directions.txt
./assemble roots.in profiles.out <directions.txt >masks.out
cmp "$p/certificates/HIGH-MASKS.txt" masks.out
sed -e 's@/tmp/resreg-next-204/order208-exceptional-components.in@roots.in@' -e 's@/tmp/profiles216.out@profiles.out@' -e 's@/tmp/even-16-20.in@directions.txt@' -e 's@/tmp/exc20all.out@masks.out@' "$p/scripts/pop.py" >pop.py
python3 pop.py >result
cmp "$p/certificates/POPULATIONS.txt" result
grep -Fx "Counter({'NO_POP': 423})" result
echo "Order-216 spectrum with twenty highs excluded."
