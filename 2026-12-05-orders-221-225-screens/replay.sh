#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t=$(mktemp -d);trap 'rm -r -- "$t"' EXIT
prior=../2026-12-05-integral-audit-through87
prev=../2026-12-05-integral-audit-through104
quad=../2026-12-05-rank-one-quadratic-closure
# The alternative paths allow replay in the cloud working copy before publication.
if [[ ! -d "$prior" ]]; then prior=../git-progress-resreg-integral-audit-through87; fi
if [[ ! -d "$prev" ]]; then prev=../git-progress-resreg-integral-audit-through104; fi
if [[ ! -d "$quad" ]]; then quad=../git-progress-resreg-rank-one-quadratic-closure; fi
for a in roots degrees;do
 g++ -O3 -std=c++17 "scripts/$a.cpp" -o "$t/$a"
 "$t/$a" 221 225 | LC_ALL=C sort > "$t/$a.txt"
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
python3 scripts/local.py "$t/zero.txt" > "$t/local.txt"
python3 scripts/hosts.py "$t/zero.txt" > "$t/hosts.txt"
for f in one two coupled-inputs coupled zero quadr-results local hosts;do cmp "$t/$f.txt" "certificates/$f.txt";done
python3 scripts/order221.py > "$t/221"
cmp "$t/221" certificates/ORDER221.txt
echo 'Orders 221–223 excluded'
