#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 - <<'PY'
from pathlib import Path
rows=[line.split('\t') for line in Path('PARTITIONS.tsv').read_text().splitlines()]
assert len(rows)==25 and all(len(x)==3 for x in rows)
expected=[(0,i) for i in range(-6,8)]+[(1,i) for i in range(-5,6)]
assert [(int(a),int(b)) for a,b,_ in rows]==expected
for _,_,d in rows:
 assert d.startswith('2026-12-05-order-192-rank5-') and '/' not in d
 assert (Path('..')/d/'replay.sh').is_file(),d
print('25 generator partitions accounted for',flush=True)
PY
if [[ ${1:-} == --check-index ]];then exit 0;fi
if [[ $# -eq 2 ]];then
 path=$(awk -F '\t' -v c="$1" -v k="$2" '$1==c && $2==k{print $3}' PARTITIONS.tsv)
 test -n "$path"
 bash "../$path/replay.sh"
elif [[ $# -eq 0 ]];then
 while read -r path;do
   printf 'Replaying %s\n' "$path"
   bash "../$path/replay.sh"
 done < <(cut -f3 PARTITIONS.tsv | sort -u)
else
 printf 'Usage: %s [--check-index | CUT FIRST_PAIRING]\n' "$0" >&2;exit 2
fi
