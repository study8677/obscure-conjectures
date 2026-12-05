#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t=$(mktemp -d); trap 'rm -r -- "$t"' EXIT
corr=../2026-12-05-quadratic-projector-correction
src=../2026-12-05-order-192-first
prior=../2026-12-05-integral-audit-through87
python3 "$corr/scripts/fix.py" "$src" "$t"
python3 "$prior/scripts/integral_only.py" "$t/roots.cpp" "$t/degrees.cpp"
for a in roots degrees; do
 g++ -O3 -std=c++17 "$t/$a.cpp" -o "$t/$a"
 "$t/$a" 199 203 | LC_ALL=C sort > "$t/$a.txt"
 cmp "$t/$a.txt" certificates/INTEGRAL_ROSTER.txt
done
for n in 199 201 202 203; do
 grep -Fx "order $n necessary-spectra survivors 0" certificates/INTEGRAL_ROSTER.txt
done
grep -Fx 'order 200 necessary-spectra survivors 15' certificates/INTEGRAL_ROSTER.txt
prev=../2026-12-05-integral-audit-through104
export PYTHONPATH="$prior/scripts" PYTHONDONTWRITEBYTECODE=1
grep '^survivor 200 ' certificates/INTEGRAL_ROSTER.txt > "$t/200.txt"
sed '/if n>146:continue/d' "$prior/scripts/rank_one_integral_screen.py" > "$t/rankone.py"
python3 "$t/rankone.py" "$t/200.txt" > "$t/200-one.txt"
python3 "$prev/scripts/rank_two_integral_lattice.py" "$t/200-one.txt" > "$t/200-two.txt"
grep 'RETAIN$' "$t/200-two.txt" > "$t/200-coupled-inputs.txt"
python3 "$prev/scripts/rank_two_coupled_sieve.py" "$t/200-coupled-inputs.txt" > "$t/200-coupled.txt"
python3 "$prev/scripts/rank_two_zero_support.py" "$t/200-coupled.txt" > "$t/200-zero.txt"
for x in one two coupled-inputs coupled zero; do cmp "$t/200-$x.txt" "certificates/200-$x.txt"; done
test "$(wc -l < "$t/200-zero.txt")" -eq 5
