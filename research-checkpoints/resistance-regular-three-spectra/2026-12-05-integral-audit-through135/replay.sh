#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
corr=../2026-12-05-quadratic-projector-correction
prior=../2026-12-05-integral-audit-through87
prev=../2026-12-05-integral-audit-through104
src=../2026-12-05-order-192-first
python3 "$corr/scripts/fix.py" "$src" "$t"
python3 "$prior/scripts/integral_only.py" "$t/roots.cpp" "$t/degrees.cpp"
for a in roots degrees;do g++ -std=c++17 -O3 "$t/$a.cpp" -o "$t/$a";done
"$t/roots" 128 135 > "$t/roots.txt" & a=$!
"$t/degrees" 128 135 > "$t/degrees.txt" & b=$!
wait "$a";wait "$b"
diff -u <(LC_ALL=C sort "$t/roots.txt") <(LC_ALL=C sort "$t/degrees.txt")
grep '^survivor .* integer' "$t/roots.txt" | LC_ALL=C sort > "$t/inputs.txt"
cmp "$t/inputs.txt" CANDIDATES.txt
python3 "$prior/scripts/rank_one_integral_screen.py" "$t/inputs.txt" > "$t/one.txt"
cmp "$t/one.txt" RANK_ONE.txt
export PYTHONPATH="$prior/scripts"
python3 "$prev/scripts/rank_two_integral_lattice.py" "$t/one.txt" > "$t/two.txt"
cmp "$t/two.txt" RANK_TWO.txt
grep 'RETAIN$' "$t/two.txt" > "$t/coupled-inputs.txt"
cmp "$t/coupled-inputs.txt" COUPLED_INPUTS.txt
python3 "$prev/scripts/rank_two_coupled_sieve.py" "$t/coupled-inputs.txt" > "$t/coupled.txt"
cmp "$t/coupled.txt" COUPLED.txt
python3 "$prev/scripts/rank_two_zero_support.py" "$t/coupled.txt" > "$t/zero.txt"
cmp "$t/zero.txt" ZERO_SUPPORT.txt
grep '"RETAIN"' "$t/zero.txt" > "$t/high.txt"
cmp "$t/high.txt" FINAL_INPUTS.txt
test "$(wc -l < "$t/high.txt")" -eq 4
python3 scripts/check_sign_obstruction.py > "$t/sign.json"
cmp "$t/sign.json" SIGN_CERTIFICATE.json
python3 - "$t/high.txt" <<'PY'
from pathlib import Path
import json, sys
remaining=[json.loads(x)[0] for x in Path(sys.argv[1]).read_text().splitlines()]
assert remaining == [[128,21,22,[4,16,24],[3,27,97],84],
                     [128,45,46,[8,36,48],[1,19,107],68],
                     [132,27,28,[4,22,30],[3,21,107],120],
                     [135,22,25,[1,20,27],[3,24,107],134]]
PY
for n in 128 132 135; do
 row=$(python3 - "$n" <<'PY'
import json,sys
row,st,cert=json.load(open('RANK_THREE_'+sys.argv[1]+'.json'))
assert row[0]==int(sys.argv[1]) and st=='CLOSED' and cert['coupled']==[]
print(repr(tuple(row)))
PY
 )
 PYTHONDONTWRITEBYTECODE=1 python3 scripts/rank_three_coupled.py "$row" > "$t/three-$n.json"
 cmp "$t/three-$n.json" "RANK_THREE_$n.json"
done
printf 'Orders 128–135: all integral candidates excluded\n'
