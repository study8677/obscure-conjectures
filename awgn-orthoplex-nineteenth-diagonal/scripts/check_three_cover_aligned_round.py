#!/usr/bin/env python3
"""Exact support and dimension bookkeeping after two disjoint activations."""
from itertools import combinations
import json
from pathlib import Path
import sys


def certificate():
    rows = []
    for b in range(2, 6):
        budget = 6 - b
        for left in range(1, b):
            for right in range(1, b - left + 1):
                raw = b - left - right
                names = ['left_history', 'right_history', 'ordinary']
                for s in range(1, len(names) + 1):
                    for heads in combinations(names, s):
                        for k in range(raw + 1):
                            if s + k < 2 or s - 1 > budget:
                                continue
                            for active in combinations(range(raw), k):
                                before = left + 1 + right + 1 + 1 + raw + budget
                                assert before == 9
                                new_groups = 3 - (s - 1)
                                new_budget = budget - (s - 1)
                                remaining = raw - len(active)
                                assert new_groups - new_budget == 3 - budget
                                assert new_groups + remaining < 3 + raw
                                route = 'absorbs_one_history' if s == 1 and heads[0] != 'ordinary' else 'retained_fusion'
                                rows.append(dict(b=b, left=left, right=right, raw=raw, heads=heads,
                                                 selected=active, remaining=remaining, route=route,
                                                 budget_before=budget, budget_after=new_budget))
    return dict(scope='finite support and exact budget identities only', rows=rows,
                counts={k: sum(row['route'] == k for row in rows) for k in ('absorbs_one_history','retained_fusion')})


if __name__ == '__main__':
    data = certificate()
    data = json.loads(json.dumps(data))
    p = Path(__file__).resolve().parents[1]/'certificates'/'three_cover_aligned_round.json'
    if sys.argv[1:] == ['--write']:
        p.write_text(json.dumps(data, indent=2) + '\n')
    else:
        assert data == json.loads(p.read_text())
        print(json.dumps(data['counts'], sort_keys=True))
