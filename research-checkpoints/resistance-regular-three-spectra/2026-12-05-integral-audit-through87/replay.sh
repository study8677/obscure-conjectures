#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
corr=../2026-12-05-quadratic-projector-correction
src=../2026-12-05-order-192-first
python3 "$corr/scripts/fix.py" "$src" "$t"
python3 scripts/integral_only.py "$t/roots.cpp" "$t/degrees.cpp"
for a in roots degrees;do g++ -std=c++17 -O3 "$t/$a.cpp" -o "$t/$a";done
"$t/roots" 3 87 > "$t/roots.txt" & a=$!
"$t/degrees" 3 87 > "$t/degrees.txt" & b=$!
wait "$a";wait "$b"
diff -u <(LC_ALL=C sort "$t/roots.txt") <(LC_ALL=C sort "$t/degrees.txt")
grep '^survivor .* integer' "$t/roots.txt" | LC_ALL=C sort > "$t/inputs.txt"
cmp "$t/inputs.txt" CANDIDATES.txt
python3 scripts/rank_one_integral_screen.py "$t/inputs.txt" > "$t/one.txt"
cmp "$t/one.txt" RANK_ONE.txt
python3 scripts/rank_two_integral_moments.py "$t/one.txt" > "$t/two.txt"
cmp "$t/two.txt" RANK_TWO.txt
if grep -w 'RETAIN' "$t/two.txt";then exit 1;fi
wc -l "$t/inputs.txt" "$t/two.txt"
