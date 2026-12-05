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
"$t/roots" 126 127 > "$t/roots.txt" & a=$!
"$t/degrees" 126 127 > "$t/degrees.txt" & b=$!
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
test "$(wc -l < "$t/high.txt")" -eq 3
python3 scripts/make_gram.py "$src/gram_frames.cpp" "$t/gram.cpp"
g++ -std=c++17 -O3 "$t/gram.cpp" -o "$t/gram"
"$t/gram" 126_18_19_3 > "$t/1819.txt"
"$t/gram" 126_25_26_3 0 0 > "$t/2526.txt"
"$t/gram" 126_18_19_4 0 0 > "$t/four.txt"
test "$(wc -l < "$t/1819.txt")" -eq 101
test "$(wc -l < "$t/2526.txt")" -eq 28
test "$(wc -l < "$t/four.txt")" -eq 2085
python3 scripts/moments.py "$t/moments.txt" < "$t/four.txt" > "$t/kept.txt"
cmp "$t/moments.txt" RANK_FOUR_MOMENTS.txt
sha256sum -c CHUNKS.sha256
cat cert-[0-9]* | zstd -dc > "$t/certs"
(
PYTHONPATH="$src" python3 scripts/verify.py 126_18_19_3 "$t/1819.txt" RANK_THREE_1819.txt 101
PYTHONPATH="$src" python3 scripts/verify.py 126_25_26_3 "$t/2526.txt" RANK_THREE_2526.txt 28
PYTHONPATH="$src" python3 scripts/verify.py 126_18_19_4 "$t/kept.txt" "$t/certs" 1711
) | tee "$t/audit.txt"
cmp "$t/audit.txt" AUDIT.txt
