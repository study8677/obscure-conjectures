#!/usr/bin/env python3
"""Enumerate support sizes in the saturated guard reduction.

This certificate checks label partitioning and the dimension arithmetic.
It does not test the analytic compactness argument or the physical retuning.
"""
from itertools import combinations
from pathlib import Path
import json
import sys


def census(q, b):
    records = {}
    for left in range(b + 1):
        guards = set(range(q, q + left))
        by_arity = {}
        total = excluded = passed = 0
        for size in range(2, q + left + 1):
            for support in combinations(range(q + left), size):
                total += 1
                support = set(support)
                outside = guards - support
                rank = len(support) - 1
                if rank + len(outside) > left:
                    assert len(support - guards) >= 2
                    excluded += 1
                elif not (support - guards):
                    # The original guard family is independent.
                    excluded += 1
                else:
                    assert len(support - guards) == 1
                    used = len(support & guards)
                    assert 1 <= used <= left and rank == used
                    assert used + len(outside) == left
                    by_arity[used] = by_arity.get(used, 0) + 1
                    passed += 1
        assert passed + excluded == total
        assert passed == q * (2**left - 1)
        records[left] = {"candidate_supports": total, "excluded": excluded,
                         "single_macro_by_guards_used": by_arity}
    return records


def replay():
    profiles = [
        [9, [2, 2], 5], [9, [2, 3], 4], [9, [2, 4], 3], [9, [3, 3], 3],
        [10, [2, 2, 2], 4], [10, [2, 2, 3], 3],
    ]
    for h, s, b in profiles:
        assert sum(s) + b == h
        assert sum(k - 1 for k in s) + b == 7
    ranks = sorted({(len(s), b) for _, s, b in profiles})
    return {"profiles": profiles,
            "census": {f"macro{q}-guard{b}": census(q, b) for q, b in ranks},
            "scope": "Finite support labeling and dimension arithmetic only; not a proof of the six profiles."}


if __name__ == "__main__":
    out = Path(__file__).resolve().parents[1] / "certificates/saturated-guard-routes.json"
    data = json.dumps(replay(), sort_keys=True, indent=2) + "\n"
    if sys.argv[1:] == ["--write"]:
        out.write_text(data)
    elif not sys.argv[1:]:
        assert data == out.read_text()
        r = replay()
        series = list(r["census"].values())
        print(f"{len(r['profiles'])} physical profiles / {len(series)} distinct (macro, guard) pairs")
        print(f"{sum(len(row) for row in series)} stage arities / "
              f"{sum(v['candidate_supports'] for row in series for v in row.values())} candidate label supports")
    else:
        raise SystemExit("usage: verify_saturated_guard_routes.py [--write]")
