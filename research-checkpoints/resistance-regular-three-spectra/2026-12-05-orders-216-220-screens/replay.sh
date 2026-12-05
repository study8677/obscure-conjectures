#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t=$(mktemp -d);trap 'rm -r -- "$t"' EXIT
prior=../2026-12-05-integral-audit-through87
prev=../2026-12-05-integral-audit-through104
quad=../2026-12-05-rank-one-quadratic-closure
for a in roots degrees;do
 g++ -O3 -std=c++17 "scripts/$a.cpp" -o "$t/$a"
 "$t/$a" 216 220 | LC_ALL=C sort > "$t/$a.txt"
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
python3 scripts/local.py "$t/zero.txt" >"$t/local.txt"
python3 scripts/hosts.py "$t/zero.txt" >"$t/hosts.txt"
cmp "$t/local.txt" certificates/LOCAL.txt
cmp "$t/hosts.txt" certificates/HOSTS.txt
python3 - "$t" <<'PY2'
from collections import Counter
from pathlib import Path
import json,sys
p=Path(sys.argv[1])
live=Counter(json.loads(l)[0][0] for l in (p/'zero.txt').read_text().splitlines() if json.loads(l)[1]=="RETAIN")
assert live=={216:14,220:5}
q=Counter(l.split()[-2] for l in (p/'quadr-results.txt').read_text().splitlines())
assert q=={"NONSQUARE":27,"NO_SIGN_NEIGHBORS":1}
loc=Counter(int(l.split(',')[0][1:]) for l in (p/'local.txt').read_text().splitlines() if l.endswith("EXCLUDED"))
host=Counter(int(l.split()[0]) for l in (p/'hosts.txt').read_text().splitlines() if l.endswith("True"))
assert loc=={216:1} and host=={216:5,220:1}
print("Orders 217–219 excluded. Order 216 has 6 surviving spectra; order 220 has 4.")
PY2
python3 scripts/line_local.py "$t/zero.txt" >"$t/line-local.txt"
cmp "$t/line-local.txt" certificates/LINE-LOCAL.txt
python3 scripts/directions.py 17 105 >"$t/directions5"
python3 scripts/directions.py 16 92 >"$t/directions6"
for k in 5 6;do test "$(wc -l <"$t/directions$k")" -eq 29;test "$(tail -n1 "$t/directions$k")" -eq 0;done
python3 scripts/roots_input.py | python3 scripts/e8-even-sum.py >"$t/e8"
test ! -s "$t/e8"
python3 "$prev/scripts/rank_three_coupled.py" '[216,37,38,[9,27,40],[3,29,183],138]' > "$t/37-38"
cmp "$t/37-38" certificates/RANK3-37-38.json
python3 - "$t/37-38" <<'PY'
import json,sys
row,status,ledger=json.load(open(sys.argv[1]))
assert status=='CLOSED'
assert ledger['counts']=={'BASIS':140,'BOUNDS':1,'SQUARECLASS':1084,'EMPTY':139}
PY
echo 'Order 216: four retained spectra after the host, local and rank-three certificates.'
