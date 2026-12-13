#!/usr/bin/env python3
"""Enumerate label subsets satisfying the necessary rank-five support constraints."""
import json
from collections import Counter
from itertools import combinations

out = {}
for histories, covers, raw in [(1, 1, 5), (1, 2, 4), (2, 0, 5), (2, 1, 4)]:
    slots = tuple((role, i) for role, count in [('H', histories), ('C', covers), ('R', raw)]
                  for i in range(count))
    per_rank = {}
    for rank in range(1, 6):
        counts = Counter()
        for support in combinations(slots, rank+1):
            roles = Counter(role for role, _ in support)
            foreign = roles['H'] + roles['C']
            if not 1 <= foreign <= 6-raw:
                continue
            if rank == 5 and roles['R'] != raw:
                continue
            if raw == 5:
                assert foreign == 1
            counts[f"{roles['H']}H {roles['C']}C {roles['R']}R"] += 1
        per_rank[str(rank)] = dict(sorted(counts.items()))
    out[f"{histories}H {covers}C {raw}R"] = per_rank

assert out["1H 1C 5R"]["5"] == {"0H 1C 5R": 1, "1H 0C 5R": 1}
assert out["1H 2C 4R"]["5"] == {"0H 2C 4R": 1, "1H 1C 4R": 2}
assert out["2H 0C 5R"]["5"] == {"1H 0C 5R": 2}
assert out["2H 1C 4R"]["5"] == {"1H 1C 4R": 2, "2H 0C 4R": 1}
print(json.dumps(dict(scope="necessary label subset constraints only; no geometric realizability or proof dispatch checked",
                      counts=out), sort_keys=True))
