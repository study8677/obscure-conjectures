#!/usr/bin/env python3
"""Check only the exact integer bookkeeping of the D20 outer dispatch.

Does not verify realizability, geometric results, or the paper's limit.
"""
from collections import Counter
from itertools import product
import json

def route(rank_extra, large_sites, regular_sites):
    assert 2*rank_extra + large_sites + regular_sites == 20
    if rank_extra <= 1:
        return f"rank_{rank_extra}"
    if regular_sites:
        assert 1 <= regular_sites <= 16
        assert 4 <= 20 - regular_sites <= 19
        return f"prior_diagonal_{20-regular_sites}"
    return f"all_singular_codim_{rank_extra}"

# Enumerate in two different coordinates. First use the explicit budget, second
# use total points and the number of singular components (for three k values).
direct = {(d,e,b) for d,e,b in product(range(21),repeat=3) if 2*d+e+b==20}
assert len(direct)==121
for k in (3, 4, 19):
    n = k + 20
    M = n + k
    from_counts = {
      (sing-k, M-2*sing-reg, reg)
      for sing in range(k, M//2+1)
      for reg in range(M-2*sing+1)
    }
    assert from_counts == direct
    for d,e,b in from_counts:
        if route(d,e,b).startswith("prior_diagonal_"):
            assert (M-b)-(n-b)==k
            assert n-b==k+20-b
assert {route(*t) for t in direct if t[0]>=2 and t[2]} == {f"prior_diagonal_{g}" for g in range(4,20)}
assert {route(*t) for t in direct if t[0]>=2 and not t[2]} == {f"all_singular_codim_{d}" for d in range(2,11)}
assert {t for t in direct if t[0]==10} == {(10,0,0)}
print(json.dumps({
    "scope": "exact rank-excess, site count and regular-deletion routing only",
    "gap":20, "total_profiles":len(direct),
    "route_counts":dict(sorted(Counter(route(*t) for t in direct).items())),
    "profiles":[[*t,route(*t)] for t in sorted(direct)],
},ensure_ascii=False,sort_keys=True,indent=2))
