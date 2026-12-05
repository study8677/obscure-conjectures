#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
corr=../2026-12-05-quadratic-projector-correction
prior=../2026-12-05-integral-audit-through87
src=../2026-12-05-order-192-first
lean_bin="${LEAN:-lean}"
"$lean_bin" --version | grep -F 'version 4.36.0'
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|ofReduceBool)([^[:alnum:]_]|$)' Order99MomentCore.lean;then exit 1;fi
"$lean_bin" -DwarningAsError=true Order99MomentCore.lean
python3 "$corr/scripts/fix.py" "$src" "$t"
python3 "$prior/scripts/integral_only.py" "$t/roots.cpp" "$t/degrees.cpp"
for a in roots degrees;do g++ -std=c++17 -O3 "$t/$a.cpp" -o "$t/$a";done
"$t/roots" 88 104 > "$t/roots.txt" & a=$!
"$t/degrees" 88 104 > "$t/degrees.txt" & b=$!
wait "$a";wait "$b"
diff -u <(LC_ALL=C sort "$t/roots.txt") <(LC_ALL=C sort "$t/degrees.txt")
grep '^survivor .* integer' "$t/roots.txt" | LC_ALL=C sort > "$t/inputs.txt"
cmp "$t/inputs.txt" CANDIDATES.txt
export PYTHONPATH="$prior/scripts"
python3 "$prior/scripts/rank_one_integral_screen.py" "$t/inputs.txt" > "$t/one.txt"
cmp "$t/one.txt" RANK_ONE.txt
python3 scripts/rank_two_integral_lattice.py "$t/one.txt" > "$t/two.txt"
cmp "$t/two.txt" RANK_TWO.txt
grep 'RETAIN$' "$t/two.txt" > "$t/coupled-inputs.txt"
cmp "$t/coupled-inputs.txt" COUPLED_INPUTS.txt
python3 scripts/rank_two_coupled_sieve.py "$t/coupled-inputs.txt" > "$t/coupled.txt"
cmp "$t/coupled.txt" COUPLED.txt
python3 scripts/rank_two_zero_support.py "$t/coupled.txt" > "$t/zero.txt"
cmp "$t/zero.txt" ZERO_SUPPORT.txt
python3 scripts/final_three.py "$t/zero.txt" > "$t/three.txt"
cmp "$t/three.txt" RANK_THREE.txt
test -s "$t/three.txt"
wc -l "$t/inputs.txt" "$t/three.txt"
