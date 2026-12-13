#!/usr/bin/env python3
"""Abstract circuit accounting for the last h=12 three-tail profile.

Two enumerations agree on allowed supports under only the nonempty
cover/history and exterior independent-raw dimension constraints. These
are necessary conditions, not tests of geometric realizability.
"""
import itertools
import json
from collections import Counter
from functools import lru_cache


@lru_cache(None)
def supports(h, c, d, dim):
    labels = ('H',)*h + ('C',)*c + ('R',)*d
    from_subsets = set()
    for rank in range(1, dim+1):
        for subset in itertools.combinations(labels, rank+1):
            s = tuple(subset.count(kind) for kind in ('H', 'C', 'R'))
            if 1 <= s[0]+s[1] <= dim-d+1 and (rank != dim or s[2] == d):
                from_subsets.add((rank, *s))
    from_counts = {(a, i, j, k) for i, j, k in itertools.product(range(h+1), range(c+1), range(d+1))
                   if (a := i+j+k-1) in range(1, dim+1)
                   and 1 <= i+j <= dim-d+1 and (a != dim or k == d)}
    assert from_subsets == from_counts
    return sorted(from_counts)


initial = (0, 3, 6, 7)
done, todo, edges = set(), [initial], []
while todo:
    state = todo.pop()
    if state in done:
        continue
    done.add(state)
    h, c, d, dim = state
    if dim == 0:
        assert d == 0 and h+c == 2
    assert h+c+d-dim == 2
    assert 0 <= dim-d <= 1
    for rank, u, v, w in supports(*state):
        dest = (h-u+1, c-v, d-w, dim-rank)
        assert dest[3] < dim
        edges.append((state, (rank, u, v, w), dest))
        todo.append(dest)
assert supports(*initial) == [
    (rank, 0, c, rank+1-c) for rank in range(1, 8)
    for c in (1, 2) if 0 <= rank+1-c <= 6 and (rank != 7 or rank+1-c == 6)]
print(json.dumps({
    'scope': 'necessary role counts for successive circuit activations only',
    'root': initial,
    'root_supports': supports(*initial),
    'states_by_codimension': sorted(Counter(s[3] for s in done).items()),
    'states': len(done),
    'edges': len(edges),
    'transitions': sorted(edges)
}, sort_keys=True, indent=2))
