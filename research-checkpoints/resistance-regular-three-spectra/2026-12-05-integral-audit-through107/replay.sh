#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
corr=../2026-12-05-quadratic-projector-correction
prior=../2026-12-05-integral-audit-through87
prev=../2026-12-05-integral-audit-through104
src=../2026-12-05-order-192-first
lean_bin="${LEAN:-lean}"
"$lean_bin" --version | grep -F 'version 4.36.0'
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|ofReduceBool)([^[:alnum:]_]|$)' Order105Congruence.lean;then exit 1;fi
"$lean_bin" -DwarningAsError=true Order105Congruence.lean
python3 "$corr/scripts/fix.py" "$src" "$t"
python3 "$prior/scripts/integral_only.py" "$t/roots.cpp" "$t/degrees.cpp"
for a in roots degrees;do g++ -std=c++17 -O3 "$t/$a.cpp" -o "$t/$a";done
"$t/roots" 105 107 > "$t/roots.txt" & a=$!
"$t/degrees" 105 107 > "$t/degrees.txt" & b=$!
wait "$a";wait "$b"
diff -u <(LC_ALL=C sort "$t/roots.txt") <(LC_ALL=C sort "$t/degrees.txt")
grep '^survivor .* integer' "$t/roots.txt" | LC_ALL=C sort > "$t/inputs.txt"
cmp "$t/inputs.txt" CANDIDATES.txt
python3 "$prior/scripts/rank_one_integral_screen.py" "$t/inputs.txt" > "$t/one.txt"
cmp "$t/one.txt" RANK_ONE.txt
grep -q '^(105, 24, 26, (3, 20, 28), (2, 19, 83), 95) RETAIN$' "$t/one.txt"
test "$(grep -c 'RETAIN$' "$t/one.txt")" -eq 1
PYTHONPATH="$prev/scripts:$prior/scripts" python3 scripts/rank_two_high_cliques_gcd.py > "$t/high.txt"
cmp "$t/high.txt" ORDER105.txt
grep -q '"CLOSED"' "$t/high.txt"
wc -l "$t/inputs.txt" "$t/high.txt"
