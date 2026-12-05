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
"$t/roots" 108 111 > "$t/roots.txt" & a=$!
"$t/degrees" 108 111 > "$t/degrees.txt" & b=$!
wait "$a";wait "$b"
diff -u <(LC_ALL=C sort "$t/roots.txt") <(LC_ALL=C sort "$t/degrees.txt")
grep '^survivor .* integer' "$t/roots.txt" | LC_ALL=C sort > "$t/inputs.txt"
cmp "$t/inputs.txt" CANDIDATES.txt
python3 "$prior/scripts/rank_one_integral_screen.py" "$t/inputs.txt" > "$t/one.txt"
cmp "$t/one.txt" RANK_ONE.txt
PYTHONPATH="$prior/scripts" python3 "$prev/scripts/rank_two_integral_lattice.py" "$t/one.txt" > "$t/two.txt"
cmp "$t/two.txt" RANK_TWO.txt
grep 'RETAIN$' "$t/two.txt" > "$t/high-inputs.txt"
cmp "$t/high-inputs.txt" RANK_HIGH_INPUTS.txt
python3 "$prev/scripts/rank_three_coupled.py" '(108,16,15,(2,12,18),(3,39,65),84)' > "$t/three1.json"
python3 "$prev/scripts/rank_three_coupled.py" '(108,21,22,(2,18,24),(3,23,81),96)' > "$t/three2.json"
cmp "$t/three1.json" RANK_THREE_1516.json
cmp "$t/three2.json" RANK_THREE_2122.json
grep -q '"CLOSED"' "$t/three1.json"; grep -q '"CLOSED"' "$t/three2.json"
python3 scripts/make_rank_four.py "$src/gram_frames.cpp" "$t/gram.cpp"
g++ -std=c++17 -O3 "$t/gram.cpp" -o "$t/gram"
"$t/gram" 108_15_16_4 0 0 > "$t/gram.rows"
test "$(wc -l < "$t/gram.rows")" -eq 2099
python3 scripts/rank_four_moments.py "$t/moments.txt" < "$t/gram.rows" > "$t/kept.txt"
cmp "$t/moments.txt" RANK_FOUR_MOMENTS.txt
sha256sum -c CHUNKS.sha256
cat cert-[0-9]* | zstd -dc > "$t/certs.jsonl"
PYTHONPATH="$src" python3 scripts/verify_lp.py "$t/kept.txt" "$t/certs.jsonl"
