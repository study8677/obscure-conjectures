#!/usr/bin/env python3
"""Finite replay of exact old-to-new support and guard transport."""
from itertools import product, combinations
import json
out = dict(stages=0, transitions=0, guard_survivors=0, frozen_memberships=0)
for n in range(2, 7):
    for flags in product((False, True), repeat=n):
        for x in range(n):
            if not flags[x]:
                continue
            guards = [j for j in range(n) if not flags[j]]
            for s in range(1,len(guards)+1):
                for take in combinations(guards,s):
                    pos = set(take) | {x}
                    outside = [j for j in range(n) if j not in pos]
                    key = {j:i for i,j in enumerate(outside)}
                    anchor = len(outside)
                    merge = lambda j: anchor if j in pos else key[j]
                    B = {} 
                    for j in range(n):
                        B.setdefault(merge(j),set()).add(j)
                    assert B[anchor]==pos and all(B[key[j]]=={j} for j in outside)
                    survivors = [(merge(j),j) for j in guards if j not in pos]
                    assert len(survivors)==len(guards)-s
                    assert all(k!=anchor and B[k]=={j} for k,j in survivors)
                    assert len({k for k,j in survivors})==len(survivors)
                    out['guard_survivors']+=len(survivors)
                    out['transitions']+=1
                    for j in range(n):
                        for site in (2*j,2*j+1,3*n+j):
                            assert site in {2*i+t for i in B[merge(j)] for t in (0,1)}|{3*n+i for i in B[merge(j)]}
                            out['frozen_memberships']+=1
        out['stages']+=1
print(json.dumps({'scope':'Finite label and frozen support transport through one guard-only capture; not geometric or recursive correctness.',**out},sort_keys=True))
