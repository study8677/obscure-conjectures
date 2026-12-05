#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t=$(mktemp -d);trap 'rm -r -- "$t"' EXIT
corr=../2026-12-05-quadratic-projector-correction
src=../2026-12-05-order-192-first
prior=../2026-12-05-integral-audit-through87
prev=../2026-12-05-integral-audit-through104
quad=../2026-12-05-rank-one-quadratic-closure
python3 "$corr/scripts/fix.py" "$src" "$t"
for a in roots degrees;do
 g++ -O3 -std=c++17 "$t/$a.cpp" -o "$t/$a"
 "$t/$a" 210 215 | LC_ALL=C sort > "$t/$a.txt"
 cmp "$t/$a.txt" certificates/ROSTER.txt
done
export PYTHONPATH="$prior/scripts" PYTHONDONTWRITEBYTECODE=1
grep ' integer ' certificates/ROSTER.txt > "$t/integral.txt"
grep ' quadratic ' certificates/ROSTER.txt > "$t/quadratic.txt"
sed '/if n>146:continue/d' "$prior/scripts/rank_one_integral_screen.py" > "$t/rankone.py"
python3 "$t/rankone.py" "$t/integral.txt" > "$t/one.txt"
python3 "$prev/scripts/rank_two_integral_lattice.py" "$t/one.txt" > "$t/two.txt"
grep 'RETAIN$' "$t/two.txt" > "$t/coupled-inputs.txt"
python3 "$prev/scripts/rank_two_coupled_sieve.py" "$t/coupled-inputs.txt" > "$t/coupled.txt"
python3 "$prev/scripts/rank_two_zero_support.py" "$t/coupled.txt" > "$t/zero.txt"
python3 "$quad/scripts/verify.py" "$t/quadratic.txt" > "$t/quadr-results.txt"
for f in one two coupled-inputs coupled zero quadr-results;do cmp "$t/$f.txt" "certificates/$f.txt";done
grep -q NONSQUARE "$t/quadr-results.txt"
if grep -v NONSQUARE "$t/quadr-results.txt"; then exit 1; fi
python3 - "$t/zero.txt" <<'PY2'
from collections import Counter
import json,sys
rows=[json.loads(line) for line in open(sys.argv[1])]
live=Counter(row[0][0] for row in rows if row[1]=="RETAIN")
assert live=={210:6,215:1}
assert len(rows)==8 and sum(row[1]=="CLOSED" for row in rows)==1
print("Orders 211–214 excluded; 210 has six spectra before the separate degree-23/28 exclusion; 215 has one.")
PY2
