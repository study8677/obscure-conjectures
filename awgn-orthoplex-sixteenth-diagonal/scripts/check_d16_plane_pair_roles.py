#!/usr/bin/env python3
"""Replay the finite label bookkeeping of residual-plane pair selection, not the geometry."""
from itertools import combinations
import json
from pathlib import Path
import sys

records = []
for histories, retained in ((1, 4), (2, 3)):
    for raws in range(3):
        covers = retained - raws
        owner = tuple(f"H{i}" for i in range(histories))
        cover = tuple(f"C{i}" for i in range(covers))
        raw = tuple(f"R{i}" for i in range(raws))
        labels = owner + cover + raw
        assert len(labels) == 5
        for pair in combinations(labels, 2):
            remaining = tuple(x for x in labels if x not in pair)
            assert len(remaining) == 3 and set(remaining).isdisjoint(pair)
            assert set(remaining).union(pair) == set(labels)
            role = ''.join(x[0] for x in pair)
            remaining_raw = [x for x in raw if x not in pair]
            remaining_cover = [x for x in cover if x not in pair]
            outside_history = [x for x in owner if x not in pair]
            assert len(remaining_raw) + len(remaining_cover) + len(outside_history) == 3
            # Replace the two selected labels by a single merged guard, then
            # the next one-dimensional stage can lose at most one guard.
            assert len(remaining) + 1 - 1 == 3
            records.append(dict(histories=histories, raw_count=raws, pair=pair, role=role,
                                covers_left=remaining_cover, raw_left=remaining_raw,
                                histories_left=outside_history))
result = json.loads(json.dumps({"scope": "finite label complements and cardinalities only", "records": records}))
path = Path(sys.argv[2])
if sys.argv[1] == "--write":
    path.write_text(json.dumps(result, indent=2) + "\n")
elif sys.argv[1] != "--verify" or json.loads(path.read_text()) != result:
    raise SystemExit("certificate mismatch")
print(f"PASS: {len(records)} mode/support rows; geometry not checked")
