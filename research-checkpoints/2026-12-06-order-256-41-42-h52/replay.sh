#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
k=256-41-42-8-52
c++ -O3 -std=c++17 scripts/gram.cpp -o "$t/gram"
"$t/gram" "$k" 0 4 -100000 100000 -100000 100000 -100000 100000 2>"$t/gram.txt" | awk '{print NR-1,$0}' >"$t/bases"
diff -u certificates/gram.txt "$t/gram.txt"
python3 -I scripts/verify.py "$k" verify certificates/moments.gz <"$t/bases" | tee "$t/moments"
grep -E '^bases=53; exact exclusions=52; residual=1;' "$t/moments"
python3 - "$t/bases" <<'PY'
import sys,gzip,json
rows={int(s.split()[0]) for s in open(sys.argv[1])}
covered={json.loads(s)[0] for s in gzip.open('certificates/moments.gz','rt')}
assert rows-covered=={26}
PY
awk '$1==26' "$t/bases" >"$t/local.txt"
python3 scripts/local.py "$k" "$t/local.txt" certificates/branches.jsonl
