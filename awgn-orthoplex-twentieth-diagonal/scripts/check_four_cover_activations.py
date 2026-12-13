#!/usr/bin/env python3
"""Enumerate owner-labelled states under the abstract activation budget.

An admissible combinatorial step need not be physically realizable. This
does not verify the geometric test that authorizes a step in the Lean proof.
"""
import itertools
import json
from collections import Counter, deque
from pathlib import Path
import sys


def states():
    initial = ((1, 2, 4, 8), (), 5, 0)
    queue, seen = deque([initial]), {initial}
    edges = set()
    while queue:
        old = queue.popleft()
        fresh, history, raw, probe = old
        heads = tuple((False, i) for i in fresh) + tuple((True, i) for i in history)
        all_groups = fresh + history
        assert sum(all_groups) == 15
        assert all(not i & j for i, j in itertools.combinations(all_groups, 2))
        assert len(all_groups) + raw + probe == 9
        assert len(history) <= probe and raw + probe <= 6
        assert 3 <= len(all_groups) <= 4
        for count in range(1, len(heads) + 1):
            for take in itertools.combinations(heads, count):
                pool = sum(i for _, i in take)
                for w in range(raw + 1):
                    if count + w < 2 or probe + count + w - 1 + raw - w > 6:
                        continue
                    assert count <= 2
                    assert len(all_groups) != 3 or count == 1
                    nf = tuple(i for i in fresh if (False, i) not in take)
                    nh = tuple(sorted([i for i in history if (True, i) not in take] + [pool]))
                    new = nf, nh, raw - w, probe + count + w - 1
                    edges.add((old, new))
                    if new not in seen:
                        seen.add(new)
                        queue.append(new)
    terminal = Counter()
    for fresh, hist, raw, probe in seen:
        if fresh:
            continue
        if len(hist) == 4:
            assert raw <= 1 and raw + probe == 5
        else:
            assert len(hist) == 3 and raw <= 3 and raw + probe == 6
        terminal[f"history={len(hist)},raw={raw},probe={probe}"] += 1
    return {"states": len(seen), "edges": len(edges), "fully_covered": dict(sorted(terminal.items()))}


if __name__ == "__main__":
    got = states()
    cert = Path(__file__).resolve().parents[1] / "certificates" / "four-cover-activations.json"
    if sys.argv[1:] == ["--emit"]:
        print(json.dumps(got, indent=2))
    else:
        assert got == json.loads(cert.read_text(encoding="utf-8")), got
        print(f"PASS {got['states']} abstract states and {got['edges']} transitions")
