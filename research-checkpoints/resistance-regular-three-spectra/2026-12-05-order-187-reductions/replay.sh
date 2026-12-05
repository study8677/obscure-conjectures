#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONPATH="../2026-12-05-order-180-186/replay"
d="$(mktemp -d)"
trap 'rm -rf "$d"' EXIT
sha256sum -c SHA256SUMS
zstd -dc LOW_PROJ_187_NONNEG.jsonl.zst > "$d/low.jsonl"
python3 ordinal187_low_projection.py verify "$d/low.jsonl"
python3 ordinal187_anchor.py verify ANCHOR_187.jsonl
python3 - "$d/low.jsonl" <<'PY'
import json,sys
with open(sys.argv[1]) as f: a=[json.loads(s) for s in f]
assert len(a)==4232 and all(c is not None for _,_,c in a)
with open('ANCHOR_187.jsonl') as f:
 a={(w,m) for w,m,c in map(json.loads,f) if c is None}
assert a=={(0,m) for m in range(1,13)} | {(1,m) for m in range(5,20)}
print('PASS: all 4232 projections with at most three distinct low types excluded.')
PY
