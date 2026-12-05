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
"$t/roots" 145 146 > "$t/roots.txt" & a=$!
"$t/degrees" 145 146 > "$t/degrees.txt" & b=$!
wait "$a";wait "$b"
diff -u <(LC_ALL=C sort "$t/roots.txt") <(LC_ALL=C sort "$t/degrees.txt")
grep '^survivor .* integer' "$t/roots.txt" | LC_ALL=C sort > "$t/inputs.txt"
cmp "$t/inputs.txt" CANDIDATES.txt
row='(145,26,27,(5,20,29),(3,26,115),100)'
python3 - <<'PY'
import json
row,state,cert=json.load(open('CERTIFICATE.json'))
assert row==[145,26,27,[5,20,29],[3,26,115],100]
assert state=='CLOSED' and cert['coupled']==[]
PY
prior135=../2026-12-05-integral-audit-through135
PYTHONDONTWRITEBYTECODE=1 python3 "$prior135/scripts/rank_three_coupled.py" "$row" > "$t/rank-three.json"
cmp "$t/rank-three.json" CERTIFICATE.json
printf 'All integral candidates at orders 145–146 excluded\n'
