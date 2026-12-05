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
"$t/roots" 165 174 > "$t/roots.txt" & a=$!
"$t/degrees" 165 174 > "$t/degrees.txt" & b=$!
wait "$a";wait "$b"
diff -u <(LC_ALL=C sort "$t/roots.txt") <(LC_ALL=C sort "$t/degrees.txt")
grep '^survivor .* integer' "$t/roots.txt" | LC_ALL=C sort | cmp - CANDIDATES.txt
check="$base/../2026-12-05-integral-audit-through149/scripts"
simple="$base/../2026-12-05-integral-audit-through159/scripts"
PYTHONDONTWRITEBYTECODE=1 PYTHONPATH="$check:$simple" python3 scripts/check_roster.py | cmp - CASES.tsv
(cd certificates; sha256sum -c CHUNKS.sha256)
cat certificates/chunk-* | zstd -dc | tar -C "$t" -xf -
(cd "$t"; sha256sum -c "$base/certificates/ARCHIVE.sha256")
pref=../2026-12-05-order-192-rank5-gram-prefix-intervals/scripts/make_gram_prefix.py
python3 "$pref" "$src/gram_frames.cpp" "$t/gram.cpp"
python3 - "$t/gram.cpp" <<'PY2'
from pathlib import Path
import sys
p=Path(sys.argv[1]);s=p.read_text()
a='const bool fastRank5 = label=="192_21_22_5";'
assert s.count(a)==1
p.write_text(s.replace(a,'const bool fastRank5 = label=="192_21_22_5" || label=="165B";'))
PY2
python3 - "$check/verify_cap_fast.cpp" "$t/cap.cpp" <<'PY'
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
src="cout<<line<<'\\n';++kept;continue;"
dst="cout<<index-1<<'\\t'<<line<<'\\n';++kept;continue;"
assert s.count(src)==1
Path(sys.argv[2]).write_text(s.replace(src,dst))
PY
g++ -std=c++17 -O3 "$t/gram.cpp" -o "$t/gram"
g++ -std=c++17 -O3 "$t/cap.cpp" -o "$t/cap"
cd "$t"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 PYTHONPATH="$check"
band() {
 local b="$1" prefix="$2" second="$3" final="$4" c k h
 c=$(cut -d_ -f1 <<< "$b"); k=$(cut -d_ -f2 <<< "$b")
 python3 "$base/scripts/join_cap.py" "$b" "$prefix" "$second" "$final" > "$b.cap"
 mkfifo "$b.fifo"
 sha256sum < "$b.fifo" | cut -d' ' -f1 > "$b.sha" & h=$!
 ./gram 165B "$c" "$c" "$k" "$((k+1))" | tee "$b.fifo" |
  ./cap 5 60 105 5 8 228 1 /dev/stdin "$b.cap" |
  awk -F '\t' -v base="$b" -v p="$prefix" -v s="$second" \
    '{kind=($1<p?"prefix":($1<p+s?"second":"final"));print $2 > (base "." kind ".keep")}'
 wait "$h"
 cmp "$b.sha" <(awk -v path="gram165/part_$b.in" '$2==path{print $1}' "$base/GRAM.sha256")
 for stage in prefix second final;do touch "$b.$stage.keep";done
}
pids=()
while read -r b p s f;do band "$b" "$p" "$s" "$f" & pids+=("$!"); done < "$base/BANDS.tsv"
failed=0
for pid in "${pids[@]}"; do wait "$pid" || failed=1;done
test "$failed" -eq 0
for stage in prefix second final;do
 name=$(tr '[:lower:]' '[:upper:]' <<< "$stage")
 out=$(printf 'FAST_%s_165B.in' "$name")
 cert=$(printf 'REPLAY_%s_165B.jsonl' "$name")
 cat [01]_*."$stage".keep > "$out"
 grep -F "  $out" "$base/GRAM.sha256" | sha256sum -c -
 python3 "$check/certify_frames.py" 165B "$out" verify "$cert"
done
while read -r i;do
 python3 "$base/scripts/conditional_165B.py" "$i" FAST_PREFIX_165B.in "COND_PREFIX_165B_$i.jsonl"
done < "$base/OPEN_PREFIX_165B.list"
for x in 165A 165C 165D 168A 168B 168C 171A 174A;do
 ./gram "$x" > "GRAM_$x.in"
 grep -F "  GRAM_$x.in" "$base/GRAM.sha256" | sha256sum -c -
 python3 "$check/certify_frames.py" "$x" "GRAM_$x.in" verify "REPLAY_$x.jsonl"
done
while read -r i;do
 python3 "$base/scripts/conditional_168A.py" "$i" "COND_168A_$i.jsonl"
done < "$base/OPEN_168A.list"
printf 'Orders 165–174: all 21 integral candidates excluded\n'
