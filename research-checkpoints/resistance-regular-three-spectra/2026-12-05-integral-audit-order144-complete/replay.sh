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
"$t/roots" 144 144 > "$t/roots.txt" & a=$!
"$t/degrees" 144 144 > "$t/degrees.txt" & b=$!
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
cmp "$t/high.txt" FINAL_INPUTS.txt
test "$(wc -l < CANDIDATES.txt)" -eq 17
test "$(wc -l < FINAL_INPUTS.txt)" -eq 6
root=..
prep="$root/2026-12-05-order-144-rank-five-first-slice/scripts/make_gram.py"
pref="$root/2026-12-05-order-192-rank5-gram-prefix-intervals/scripts/make_gram_prefix.py"
python3 scripts/make_gram.py "$prep" "$src/gram_frames.cpp" "$pref" "$t/gram.cpp"
g++ -O3 -std=c++17 "$t/gram.cpp" -o "$t/gram"
g++ -O3 -std=c++17 scripts/support.cpp -o "$t/support"
part() {
 local c="$1" i="$2" total="$3" closed="$4" n="$5" p="$6" f="$7"
 local id="c$c-first-$i" w="$t/c$c-first-$i"
 mkdir "$w"
 "$t/gram" 144_15_16_5 "$c" "$c" "$i" "$i" |
  "$t/support" 2>"$w/stats" |
  awk -F '\t' -v k="$w/ids" '{print $1 > k;print $2}' > "$w/retained"
 grep -Fxq "$total rows $closed closed $n retained" "$w/stats"
 cmp "$w/ids" <(zstd -dc "$id.indices.zst")
 zstd -dc "$id.jsonl.zst" > "$w/cert"
 PYTHONDONTWRITEBYTECODE=1 PYTHONPATH="$src" python3 scripts/verify.py "$w/retained" "$w/cert" "$p" "$f"
 printf '%s %s %s %s %s %s %s\n' "$c" "$i" "$total" "$closed" "$n" "$p" "$f" > "$w/verified"
}
pids=()
while read -r c i total closed n p f; do
 part "$c" "$i" "$total" "$closed" "$n" "$p" "$f" & pids+=("$!")
done < RANK5_PARTITIONS.tsv
failed=0
for pid in "${pids[@]}"; do wait "$pid" || failed=1;done
test "$failed" -eq 0
while read -r c i tail;do cat "$t/c$c-first-$i/verified";done < RANK5_PARTITIONS.tsv | cmp - RANK5_PARTITIONS.tsv
printf 'Order 144: 17 arithmetic candidates, all graph cases excluded\n'
if [[ "${1:-}" == --all ]];then
 for p in order-144-rank-one-signed order-144-rank-two-zero order-144-rank-three-four \
  order-144-rank-five-dot-floor order-144-rank-five-positive-first order-144-rank-five-one-low-positive;do
  bash "../2026-12-05-$p/replay.sh"
 done
fi
