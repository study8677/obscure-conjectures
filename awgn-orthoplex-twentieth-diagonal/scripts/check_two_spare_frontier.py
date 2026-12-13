#!/usr/bin/env python3
"""Reproduce the abstract h=12 rank-ten, three-history support split.

This is only integer support accounting. It does not construct vectors,
evaluate circuit realizability, or substitute for any Lean branch audit.
"""
import itertools
import json

rows = []
for q, d in ((0, 2), (1, 1)):
    labels = ("H",) * 3 + ("C",) * q + ("R",) * d
    tested = set()
    for r in (1, 2, 3):
        for v in itertools.combinations(labels, r + 1):
            h, c, b = (v.count(t) for t in ("H", "C", "R"))
            if h + c == 0 or h + c > 4 - d or (r == 3 and b != d):
                continue
            tested.add((r, h, c, b))
    check = {(r, h, c, b) for r in (1, 2, 3) for h in range(4)
             for c in range(q + 1) for b in range(d + 1)
             if h + c + b == r + 1 and 1 <= h + c <= 4 - d
             and (r != 3 or b == d)}
    assert tested == check
    for r, h, c, b in sorted(tested):
        rows.append({"retained": [q, d], "rank": r, "selected_HCR": [h, c, b]})
assert [(x["rank"], x["selected_HCR"]) for x in rows
        if x["retained"] == [1, 1] and x["selected_HCR"][0] in (0, 3)] == [
    (1, [0, 1, 1]), (2, [3, 0, 0]), (3, [3, 0, 1])]
print(json.dumps(rows, indent=2))
