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
"$t/roots" 112 125 > "$t/roots.txt" & a=$!
"$t/degrees" 112 125 > "$t/degrees.txt" & b=$!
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
cmp "$t/high.txt" RANK_HIGH_INPUTS.txt
test "$(wc -l < "$t/high.txt")" -eq 4
python3 "$prev/scripts/rank_three_coupled.py" '(112,11,12,(2,8,14),(3,39,69),52)' > "$t/three.json"
cmp "$t/three.json" RANK_THREE_1112.json
grep -q '"CLOSED"' "$t/three.json"
python3 scripts/make_gram.py "$src/gram_frames.cpp" "$t/gram.cpp"
g++ -std=c++17 -O3 "$t/gram.cpp" -o "$t/gram"
"$t/gram" 112_17_18_3 3 3 > "$t/1718.txt"
"$t/gram" 112_19_20_3 0 0 > "$t/1920.txt"
"$t/gram" 112_11_12_4 0 0 > "$t/four.txt"
test "$(wc -l < "$t/1718.txt")" -eq 2
test "$(wc -l < "$t/1920.txt")" -eq 12
test "$(wc -l < "$t/four.txt")" -eq 157
python3 scripts/moments.py "$t/moments.txt" < "$t/four.txt" > "$t/kept.txt"
cmp "$t/moments.txt" RANK_FOUR_MOMENTS.txt
(
PYTHONPATH="$src" python3 scripts/verify.py 112_17_18_3 "$t/1718.txt" RANK_THREE_1718.txt
PYTHONPATH="$src" python3 scripts/verify.py 112_19_20_3 "$t/1920.txt" RANK_THREE_1920.txt
PYTHONPATH="$src" python3 scripts/verify.py 112_11_12_4 "$t/kept.txt" RANK_FOUR.txt RANK_FOUR_GROUPS.txt
) | tee "$t/audit.txt"
cmp "$t/audit.txt" AUDIT.txt
