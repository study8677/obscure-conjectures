#!/usr/bin/env python3
"""Finite rank-ten two-pair side conditions, not existence or geometric closure."""
from itertools import combinations
import json

rows = []
for guards in range(2, 8):
    # Cover labels 0 and 1; the remaining labels are independent raw guards.
    slots = set(range(2 + guards))
    possible, proper, full, both = (set() for _ in range(4))
    for size in range(2, len(slots) + 1):
        for tup in combinations(sorted(slots), size):
            support = set(tup)
            active_covers = len(support & {0, 1})
            if not active_covers:
                continue
            possible.add(size - 1)
            if active_covers == 2:
                both.add(size - 1)
            elif len(support - {0, 1}) == guards:
                full.add(size - 1)
            else:
                proper.add(size - 1)
    expected = set(range(1, guards + 2))
    assert possible == expected
    assert both == expected
    assert full == {guards}
    assert proper == set(range(1, guards))
    # State sizes after proper-support activation: used + remaining = guards,
    # and every recursive absorption consumes at least one remaining label.
    for used in range(1, guards):
        keep = guards - used
        assert (2 + used) + (8 - used) == 10
        for absorbed in range(1, keep + 1):
            assert used + absorbed + (keep - absorbed) == guards
            assert (2 + used + absorbed) + (8 - used - absorbed) == 10
    rows.append(dict(profile=[4 + guards, 2, guards, 2], initial_ranks=sorted(possible),
                     both_covers_ranks=sorted(both), single_cover_full_ranks=sorted(full),
                     single_cover_proper_ranks=sorted(proper)))
print(json.dumps(dict(scope="labelled rank and recursive dimension budgets; geometric closure is not checked",
                      profiles=rows), sort_keys=True))
