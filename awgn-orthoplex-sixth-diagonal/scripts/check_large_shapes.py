#!/usr/bin/env python3
"""Exact finite five/six-direction census in the integer cube [-2,2]^3."""
from collections import Counter
from itertools import product, combinations

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def rank(rows):
    for a,b,c in combinations(rows,3):
        if (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])
                +a[2]*(b[0]*c[1]-b[1]*c[0])):
            return 3
    if any(a[i]*b[j]!=a[j]*b[i] for a,b in combinations(rows,2)
           for i,j in ((0,1),(0,2),(1,2))):
        return 2
    return 1

def cliques(adj, cand, sel=()):
    if len(sel) >= 5:
        yield sel
    if len(sel)==6:
        return
    for i in sorted(cand):
        yield from cliques(adj,cand & adj[i],sel+(i,))

def shape(rows):
    left=set(range(len(rows)))
    groups=[]
    while left:
        component=[left.pop()]
        for i in component:
            joined={j for j in left if dot(rows[i],rows[j])<0}
            component.extend(joined)
            left.difference_update(joined)
        groups.append((len(component),rank([rows[i] for i in component])))
    return tuple(sorted(groups))

rows=[a for a in product(range(-2,3),repeat=3) if any(a)]
adj=[{j for j in range(i+1,len(rows)) if dot(a,rows[j])<=0}
     for i,a in enumerate(rows)]
out=Counter(shape([rows[i] for i in c]) for c in cliques(adj,set(range(len(rows)))))
expected={((1,1),(2,1),(2,1)),((2,1),(3,2)),((2,1),(2,1),(2,1))}
assert out.keys()==expected, out
for k,v in sorted(out.items()):
    print(k,v)
print("PASS",sum(out.values()),"finite five- and six-ray subsets")
