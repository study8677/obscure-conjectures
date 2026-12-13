#!/usr/bin/env python3
"""Reproduce timewise lifts to distinct original-block pairs exactly."""
import itertools
import json
from fractions import Fraction as F

stats = dict(fixtures=0, coarse_edges=0, pointwise_pairs=0, changed_witnesses=0)
def dot(a, b):
    return sum(x*y for x,y in zip(a,b))
for g in range(2, 6):
    labels = list(range(g))
    size = [(i % 3)+2 for i in labels]
    ij = list(itertools.combinations(labels,2))
    owners = [(i,a) for i in labels for a in range(size[i])]
    for seed in range(24):
        edges = [(b,a) if (t+seed)%2 else (a,b)
                 for t,(a,b) in enumerate(ij) if (t*5+seed)%7<4]
        old = {}
        for step in range(7):
            raw = {(i,a):(F((i*3+a*7+step*11+seed)%19-9,5),
                          F((i*5+a*2+step*3+seed*3)%17-8,7))
                   for i,a in owners}
            w = {(i,a):F(a+1, size[i]*(size[i]+1)//2) for i,a in owners}
            center = {i: tuple(sum(w[i,a]*raw[i,a][k] for a in range(size[i])) for k in (0,1))
                      for i in labels}
            lifted = set()
            lhs, rhs = F(0), F(0)
            for i,j in edges:
                blocks = list(itertools.product(range(size[i]), range(size[j])))
                a,b = max(blocks,key=lambda ab:dot(raw[i,ab[0]],raw[j,ab[1]]))
                observed = dot(raw[i,a],raw[j,b])
                coarse = dot(center[i],center[j])
                average = sum(w[i,u]*w[j,v]*dot(raw[i,u],raw[j,v]) for u,v in blocks)
                if observed<coarse or coarse!=average or i==j:
                    raise AssertionError("incorrect lifted score")
                key = frozenset(((i,a),(j,b)))
                if key in lifted:
                    raise AssertionError("mixed orientation duplicates")
                lifted.add(key)
                lhs += coarse
                rhs += observed
                stats["pointwise_pairs"] += len(blocks)
                stats["coarse_edges"] += 1
                stats["changed_witnesses"] += int((i,j) in old and old[i,j]!=(a,b))
                old[i,j]=(a,b)
            if lhs>rhs or len(lifted)!=len(edges):
                raise AssertionError("sum or count failed")
            stats["fixtures"] += 1
print(json.dumps({"scope": "Timewise rational convex lift for 2–5 macro groups, varying mixed orientations and moving raw endpoints; no finite selector optimality or paper theorem.", **stats}, sort_keys=True))
