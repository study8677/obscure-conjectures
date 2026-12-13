#!/usr/bin/env python3
"""Finite bookkeeping only: rank, budget, and strict descent, not geometry.

For b=4,5,6 guards and two singleton tails, enumerate every first partition,
follow-up partition, and choice of remaining compact heads in label support.
"""
from itertools import combinations
import json
from pathlib import Path

def subsets(items):
    return (frozenset(s) for k in range(len(items) + 1)
            for s in combinations(items, k))

def run():
    out = {}
    for b in (4, 5, 6):
        G = frozenset(range(b))
        counts = dict(first_routes=0, continuation_routes=0,
                      mixed_terminal_geometries=0, single_head_descents=0,
                      retained_activates=0, all_raw_supports=0)
        for A in subsets(G):
            n, e = len(A), len(G - A)
            r = 7 - n
            assert r == 7 - b + e
            for f in range(13):
                assert max(0, 2 + e + f - r) == max(0, b + f - 5)
            for heads in range(1, 4):
                if heads == 3 or (A == G and heads in (1, 2)):
                    counts["first_routes"] += 1
            if not A or A == G:
                continue
            for C in subsets(G - A):
                S = G - A - C
                assert len(A) + len(C) + len(S) == b
                if len(C) >= 2:
                    counts["all_raw_supports"] += 1
                for heads in range(1, 4):
                    if not C and heads != 3:
                        continue
                    counts["continuation_routes"] += 1
                    if heads == 3:
                        counts["mixed_terminal_geometries"] += 1
                        assert (4 + n + len(C) - 1) + (6 - b) + len(S) == 9
                    elif heads == 1:
                        counts["single_head_descents"] += 1
                        assert len(S) < e
                    else:
                        counts["retained_activates"] += 1
                        R = 9 - (2 + n + len(C))
                        assert R == 7 - b + len(S)
        out[str(b)] = counts
    return {"scope": "finite label partitions and budget identities only", "by_guard_count": out}

if __name__ == "__main__":
    path = Path(__file__).resolve().parents[1]/"certificates"/"two_tail_guard_bookkeeping.json"
    out = run()
    import sys
    if sys.argv[1:] == ["--write"]:
        path.write_text(json.dumps(out, sort_keys=True, indent=2) + "\n")
    else:
        assert json.loads(path.read_text()) == out
        print(json.dumps(out, sort_keys=True))
