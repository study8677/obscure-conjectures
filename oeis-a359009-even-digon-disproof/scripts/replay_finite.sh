#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")/.."
out="$(mktemp)"
trap 'rm -f "$out"' EXIT
{
  python3 scripts/certify_cap.py 106 --inspect-pair 5 10 74
  python3 scripts/certify_cap.py 106 --inspect-pair 5 37 101
} > "$out"
cmp "$out" certificates/INDEPENDENT_CAP106.jsonl
python3 - "$out" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    results = list(map(json.loads, f))
expected = [[[0, 5], [10, 74]], [[0, 5], [37, 101]]]
assert len(results) == len(expected)
for r, chords in zip(results, expected):
    assert r["n"] == 106 and r["defining"] == chords
    assert r["external_to_unit_via_ball"] == 1 and r["unresolved"] == []
    assert r["checked"] == {"ball_clear": 5556, "box_clear": 7}
    assert r["gap_scaled_1e15"][0] > 0
def rotate(pair, k):
    return tuple(sorted((j + k) % 106 for j in pair))
keys = {(rotate(short, k), rotate(long, k))
        for short, long in expected for k in range(106)}
assert len(keys) == 212
assert len({short for short, _ in keys}) == 106
assert all(min(j-i, 106+i-j) == 42 for _, (i,j) in keys)
print("PASS: 212 distinct ordered support pairs in the two rotation orbits.")
print("PASS: both 106-gon caps independently replayed; 5,563 competing chord labels cleared per cap.")
PY
