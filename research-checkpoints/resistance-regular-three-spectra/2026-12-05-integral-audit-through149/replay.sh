#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base="$PWD"; t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
src=../2026-12-05-order-192-first
cor=../2026-12-05-quadratic-projector-correction
src87=../2026-12-05-integral-audit-through87
python3 "$cor/scripts/fix.py" "$src" "$t"
python3 "$src87/scripts/integral_only.py" "$t/roots.cpp" "$t/degrees.cpp"
for a in roots degrees;do g++ -std=c++17 -O3 "$t/$a.cpp" -o "$t/$a";done
"$t/roots" 147 149 > "$t/roots.txt" & a=$!
"$t/degrees" 147 149 > "$t/degrees.txt" & b=$!
wait "$a";wait "$b"
diff -u <(LC_ALL=C sort "$t/roots.txt") <(LC_ALL=C sort "$t/degrees.txt")
grep '^survivor .* integer' "$t/roots.txt" | LC_ALL=C sort | cmp - CANDIDATES.txt
PYTHONDONTWRITEBYTECODE=1 python3 scripts/check_roster.py CANDIDATES.txt | cmp - CASES.tsv
(cd certificates; sha256sum -c CHUNKS.sha256)
cat certificates/chunk-* | zstd -dc | tar -C "$t" -xf -
(cd "$t"; sha256sum -c "$base/certificates/ARCHIVE.sha256")
g++ -std=c++17 -O3 "$src/gram_frames.cpp" -o "$t/gram"
g++ -std=c++17 -O3 scripts/verify_cap_fast.cpp -o "$t/cap"
cd "$t"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
for x in 147Q 147R 147S 147T 147U 147V 147X 148A 148B 148C;do
 ./gram "$x" > "GRAM_$x.in"
 grep -F "  GRAM_$x.in" "$base/GRAM.sha256" | sha256sum -c -
 if [[ "$x" == 147R ]];then
  python3 "$base/scripts/certify_147R.py" verify REPLAY_147R.jsonl
 else
  python3 "$base/scripts/certify_frames.py" "$x" "GRAM_$x.in" verify "REPLAY_$x.jsonl"
 fi
done
./gram 147W | zstd -q -o gramW.zst
zstd -dc gramW.zst | sha256sum | cut -d' ' -f1 |
 cmp - <(awk '$2=="GRAM_147W.in"{print $1}' "$base/GRAM.sha256")
./cap 5 13 134 4 7 198 1 <(zstd -dc gramW.zst) CAP_147W.out > FAST_147W.in
grep -F '  FAST_147W.in' "$base/GRAM.sha256" | sha256sum -c -
python3 "$base/scripts/certify_frames.py" 147W FAST_147W.in verify FAST_REPLAY_147W.jsonl
python3 "$base/scripts/verify_global_147W.py" | tee w-check.txt
printf '20 closed\n26 closed\n275 closed\n' | cmp - <(cut -d' ' -f1,2 w-check.txt)
python3 "$base/scripts/verify_tail.py" 147V GRAM_147V.in REPLAY_147V.jsonl TAIL_147V.jsonl
python3 "$base/scripts/verify_tail.py" 148A GRAM_148A.in REPLAY_148A.jsonl TAIL_148A.jsonl
printf 'Orders 147–149: all 15 integral candidates excluded\n'
