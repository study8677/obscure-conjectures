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
"$t/roots" 150 159 > "$t/roots.txt" & a=$!
"$t/degrees" 150 159 > "$t/degrees.txt" & b=$!
wait "$a";wait "$b"
diff -u <(LC_ALL=C sort "$t/roots.txt") <(LC_ALL=C sort "$t/degrees.txt")
grep '^survivor .* integer' "$t/roots.txt" | LC_ALL=C sort | cmp - CANDIDATES.txt
PYTHONDONTWRITEBYTECODE=1 PYTHONPATH="$base/../2026-12-05-integral-audit-through149/scripts" python3 scripts/check_roster.py CANDIDATES.txt | cmp - CASES.tsv
(cd certificates; sha256sum -c CHUNKS.sha256)
cat certificates/chunk-* | zstd -dc | tar -C "$t" -xf -
(cd "$t"; sha256sum -c "$base/certificates/ARCHIVE.sha256")
check="$base/../2026-12-05-integral-audit-through149/scripts"
g++ -std=c++17 -O3 "$src/gram_frames.cpp" -o "$t/gram"
cd "$t"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
for x in 150A 150B 150C 150D 150E 150F 150G 152A 152B 153A 154A 154B 156A;do
 ./gram "$x" > "GRAM_$x.in"
 grep -F "  GRAM_$x.in" "$base/GRAM.sha256" | sha256sum -c -
 python3 "$check/certify_frames.py" "$x" "GRAM_$x.in" verify "REPLAY_$x.jsonl"
done
for x in 150A 150B 150D 153A 154A 154B;do
 python3 "$check/verify_tail.py" "$x" "GRAM_$x.in" "REPLAY_$x.jsonl" "TAIL_$x.jsonl"
done
PYTHONPATH="$check" python3 "$base/scripts/verify_150G.py"
printf 'Orders 150–159: all 30 integral candidates excluded\n'
