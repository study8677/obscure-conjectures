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
"$t/roots" 160 161 > "$t/roots.txt" & a=$!
"$t/degrees" 160 161 > "$t/degrees.txt" & b=$!
wait "$a";wait "$b"
diff -u <(LC_ALL=C sort "$t/roots.txt") <(LC_ALL=C sort "$t/degrees.txt")
grep '^survivor .* integer' "$t/roots.txt" | LC_ALL=C sort | cmp - CANDIDATES.txt
check="$base/../2026-12-05-integral-audit-through149/scripts"
simple="$base/../2026-12-05-integral-audit-through159/scripts"
PYTHONDONTWRITEBYTECODE=1 PYTHONPATH="$check:$simple" python3 scripts/check_roster.py | cmp - CASES.tsv
(cd certificates; sha256sum -c CHUNKS.sha256)
cat certificates/chunk-* | zstd -dc | tar -C "$t" -xf -
(cd "$t"; sha256sum -c "$base/certificates/ARCHIVE.sha256")
g++ -std=c++17 -O3 "$src/gram_frames.cpp" -o "$t/gram"
cp CASES_160.json "$t/"
cd "$t"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
while read -r x;do
 ./gram "$x" > "GRAM_$x.in"
 grep -F "  GRAM_$x.in" "$base/GRAM.sha256" | sha256sum -c -
 python3 "$check/certify_frames.py" "$x" "GRAM_$x.in" verify "REPLAY_$x.jsonl"
done < "$base/CASES_160.list"
python3 - <<'PY'
import json
with open('REPLAY_160_25_26_4.jsonl') as f:
    records=[json.loads(line) for line in f]
assert [x[0] for x in records if isinstance(x,list) and x[1]=='OPEN']==[9250]
PY
for x in 160_13_14_5 160_35_38_2;do
 python3 "$check/verify_tail.py" "$x" "GRAM_$x.in" "REPLAY_$x.jsonl" "TAIL_$x.jsonl"
done
PYTHONPATH="$check" python3 "$base/scripts/conditional_rank4.py" 9250 COND_160_9250.jsonl
printf 'Orders 160–161: all 25 integral candidates excluded\n'
