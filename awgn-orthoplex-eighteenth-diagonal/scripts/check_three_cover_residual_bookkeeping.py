#!/usr/bin/env python3
"""Exact finite support and budget examples; not a geometric or Lean proof."""
import json
from itertools import combinations
from pathlib import Path
import sys

def subsets(items):
    return (frozenset(s) for k in range(len(items)+1)
            for s in combinations(items, k))

def run():
    values = {}
    for b in range(2, 6):
        counts = {"one_initial": 0, "two_initial": 0, "three_initial": 0,
                  "excluded_saturation": 0, "abstract_next_supports": 0}
        guards = frozenset(range(b))
        for H in subsets(tuple(range(3))):
            for D in subsets(tuple(guards)):
                k, c = len(H), len(D)
                if not H or k+c<2:
                    continue
                r = k+c-1
                if r>6 or 3+r+(b-c)>9:
                    # A minimal positive circuit needs r normal dimensions;
                    # each remaining raw guard is independent and exterior.
                    assert k+b>7 or k+c>7
                    counts["excluded_saturation"] += 1
                    continue
                count_key = ("one_initial", "two_initial", "three_initial")[k-1]
                counts[count_key] += 1
                heads = 4-k
                g = b-c
                dim = 6-r
                budget = dim-g
                assert budget == 7-k-b and budget>=0
                for f in range(15):
                    assert max(0, heads+g+f-dim)==max(0, f+b-3)
                for active in range(1, heads+1):
                    for picked in range(g+1):
                        if active+picked<2:
                            continue
                        if active>budget+1:
                            continue  # analogous capacity test, independent of raw subset
                        assert (heads-active+1) + (g-picked)-(dim-(active+picked-1)) == heads+g-dim
                        assert heads-active+1 < heads or g-picked < g
                        counts["abstract_next_supports"] += 1
        values[str(b)] = counts
    return {"scope": "finite rank and descent identities only", "by_guard_count": values}

if __name__ == "__main__":
    p = Path(__file__).resolve().parents[1]/"certificates"/"three_cover_residual_bookkeeping.json"
    x = run()
    if sys.argv[1:] == ["--write"]:
        p.write_text(json.dumps(x, indent=2, sort_keys=True)+"\n")
    else:
        assert json.loads(p.read_text()) == x
        print(json.dumps(x, sort_keys=True))
