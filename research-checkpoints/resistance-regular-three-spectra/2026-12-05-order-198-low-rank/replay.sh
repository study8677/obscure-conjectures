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
"$t/roots" 198 198 > "$t/roots.txt" & a=$!
"$t/degrees" 198 198 > "$t/degrees.txt" & b=$!
wait "$a";wait "$b"
diff -u <(LC_ALL=C sort "$t/roots.txt") <(LC_ALL=C sort "$t/degrees.txt")
grep '^survivor .* integer' "$t/roots.txt" | LC_ALL=C sort > "$t/inputs.txt"
cmp "$t/inputs.txt" CANDIDATES.txt
sed '/if n>146:continue/d' "$prior/scripts/rank_one_integral_screen.py" > "$t/rankone.py"
PYTHONPATH="$prior/scripts" python3 "$t/rankone.py" "$t/inputs.txt" > "$t/one.txt"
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
python3 - "$t/zero.txt" <<'PY'
import json,sys
ls=[json.loads(l)[0] for l in open(sys.argv[1])]
assert [(l[1],l[2],l[4][0]) for l in ls]==[(15,16,6),(19,20,7),(28,31,4),(37,42,2),(40,42,2),(50,52,2),(51,52,2)]
PY
check=../2026-12-05-integral-audit-through149/scripts
python3 scripts/make_gram.py "$src/gram_frames.cpp" "$t/gram.cpp"
g++ -O3 -std=c++17 "$t/gram.cpp" -o "$t/gram"
for x in 198_37_42_2 198_40_42_2 198_50_52_2 198_51_52_2;do
 "$t/gram" "$x" > "$t/rows"
 PYTHONDONTWRITEBYTECODE=1 PYTHONPATH="$check" python3 scripts/check.py \
  "$x" "$t/rows" "$x.jsonl" "$x.tail.jsonl" "$check/verify_tail.py"
done
printf 'Order 198 low-rank cases: nine simple and four rank-two spectra excluded\n'
