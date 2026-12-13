#!/usr/bin/env python3
"""Enumerate abstract role-count signatures, not physical configurations.

Assumption: three disjoint rank-one supports have been removed from four
covers and five independent raw slots. Every pair uses at least one cover.
For a subsequent rank-r circuit the support has r+1 slots, contains a
non-raw, and uses at most 4 minus the retained raw count non-raw slots.
At full rank every retained raw must be in the support.
"""
import itertools
import json

def admissible(q, d, r, h, c, b):
    return h + c + b == r + 1 and 1 <= h+c <= 4-d and (r < 3 or b == d)

rows = []
for q, d in ((0, 3), (1, 2)):
    labels = ["H"] * 3 + ["C"] * q + ["R"] * d
    from_subsets = set()
    for r in (1, 2, 3):
        for ix in itertools.combinations(range(len(labels)), r+1):
            h, c, b = (sum(labels[i] == role for i in ix) for role in "HCR")
            if admissible(q, d, r, h, c, b):
                from_subsets.add((r, h, c, b))
    from_counts = {(r,h,c,b) for r in (1,2,3) for h in range(4)
                   for c in range(q+1) for b in range(d+1)
                   if admissible(q,d,r,h,c,b)}
    assert from_subsets == from_counts
    for r,h,c,b in sorted(from_counts):
        row = {"covers":q,"raw":d,"rank":r,"selected":[h,c,b],
               "next":{"histories":4-h,"covers":q-c,"raw":d-b,"dimension":3-r}}
        assert row["next"]["histories"] + row["next"]["covers"] + row["next"]["raw"] - row["next"]["dimension"] == 3
        rows.append(row)
print(json.dumps(rows, indent=2))
