#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
for a in gram filter certify_fast; do
 c++ -O3 -std=c++17 "scripts/$a.cpp" -o "$t/$a"
done
python3 scripts/coverage.py certificates/roster.txt | diff - certificates/coverage.txt
cat certificates/moments.xz.* | xz -dc | python3 scripts/split_proof.py "$t/base.tsv" "$t/aux.jsonl"
gzip -n "$t/aux.jsonl"
"$t/gram" 240-37-38 2>"$t/gram.txt" | "$t/filter" 240-37-38 2>"$t/filter.txt" |
 "$t/certify_fast" "$t/base.tsv" 2>"$t/results.txt" |
 python3 -I scripts/verify.py 240-37-38 verify "$t/aux.jsonl.gz" | tee "$t/aux.txt"
diff -u certificates/gram.txt "$t/gram.txt"
diff -u certificates/filter.txt "$t/filter.txt"
cat "$t/results.txt"
python3 - "$t" <<'PY'
import re,sys
from pathlib import Path
p=Path(sys.argv[1])
x,y=([int(i) for i in re.findall(r'\d+', (p/j).read_text())] for j in ('results.txt','aux.txt'))
assert x[0]==379938 and x[2]==y[0] and x[1]+y[1]==379938 and y[2]==0,(x,y)
print('All 379938 remaining Gram bases excluded by exact replay.')
PY
