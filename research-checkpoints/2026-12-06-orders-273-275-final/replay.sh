#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
c++ -O3 -std=c++17 scripts/gram.cpp -o "$t/gram"
while read -r k; do
 "$t/gram" "$k" 0 4 -100000 100000 -100000 100000 -100000 100000 2>"$t/gram.txt" | awk '{print NR-1,$0}' >"$t/bases"
 diff -u "certificates/$k.txt" "$t/gram.txt"
 python3 -I scripts/verify.py "$k" verify "certificates/$k.gz" <"$t/bases"
 python3 - "$k" "$t/bases" "$t/residual" <<'PY'
import gzip,json,sys
k,p,o=sys.argv[1:]
rows={int(s.split()[0]):s for s in open(p)}
cov={json.loads(s)[0] for s in gzip.open(f'certificates/{k}.gz','rt')}
remain={0} if k in ('273-16-18-1-240','273-34-36-4-210') else set()
assert rows.keys()-cov==remain and cov<=rows.keys()
with open(o,'w') as f:
 for i in remain:f.write(rows[i])
PY
 if test -s "$t/residual";then python3 -I scripts/hexagon.py "$k" "$t/residual"; fi
done <certificates/keys.txt
echo 'Final candidates at orders 273 and 275 excluded.'
