#!/usr/bin/env python3
"""Exact finite bookkeeping of three-head support masks, not a geometric proof."""
from itertools import combinations
from pathlib import Path
import json
import sys


def cert():
    out = []
    for b in range(2, 6):
        for spent in range(1, b + 1):  # the first circuit contains one ordinary head and at least one raw
            g = b - spent
            budget = 6 - b
            shapes = {k: 0 for k in ("absorb_raw", "merge_three", "merge_history_and_bare",
                                      "disjoint_one_bare", "disjoint_two_bare")}
            for mask in range(1, 8):  # history bit 0; two ordinary heads bits 1 and 2
                h = int(bool(mask & 1))
                bare = (mask >> 1).bit_count()
                heads = h + bare
                for take in range(g + 1):
                    if heads + take < 2 or heads - 1 > budget:
                        continue
                    for support in combinations(range(g), take):
                        keep = tuple(j for j in range(g) if j not in support)
                        assert len(support) + len(keep) == g
                        r = heads + len(support) - 1
                        new = budget - (heads - 1)
                        assert new >= 0
                        assert 3 - heads + 1 - new == 3 - budget
                        assert (3 - heads + 1) + len(keep) < 3 + g
                        assert (spent + 1) + 2 + r + len(keep) + new == 9
                        if h:
                            route = ("absorb_raw", "merge_history_and_bare", "merge_three")[bare]
                            if bare == 0:
                                assert len(keep) < g and new == budget
                        else:
                            route = ("disjoint_one_bare", "disjoint_two_bare")[bare - 1]
                        shapes[route] += 1
            out.append({"b": b, "first_raw": spent, "remaining_raw": g,
                        "normal_budget": budget, "supports": shapes})
    return {"scope": "finite support masks, normal budget conservation and descent",
            "rows": out, "checked_supports": sum(sum(r["supports"].values()) for r in out)}


if __name__ == "__main__":
    p = Path(__file__).resolve().parents[1]/"certificates"/"three_cover_recurrence.json"
    actual = cert()
    if sys.argv[1:] == ["--write"]:
        p.write_text(json.dumps(actual, indent=2) + "\n")
    else:
        assert actual == json.loads(p.read_text())
        print(f'PASS {actual["checked_supports"]} support masks')
