#!/usr/bin/env python3
"""Exact finite fixture for nonacute 6--8-ray component patterns in R^4."""
from collections import Counter
from fractions import Fraction as F
from itertools import product

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def rank(rows):
    a = [[F(x) for x in row] for row in rows]
    n=0
    for j in range(4):
        i=next((i for i in range(n,len(a)) if a[i][j]),None)
        if i is None:
            continue
        a[n],a[i]=a[i],a[n]
        diag=a[n][j]
        for i in range(n+1,len(a)):
            c=a[i][j]/diag
            a[i]=[x-c*y for x,y in zip(a[i],a[n])]
        n+=1
    return n

def shape(rows):
    remain=set(range(len(rows)))
    out=[]
    while remain:
        ids=[remain.pop()]
        for i in ids:
            attach={j for j in remain if dot(rows[i],rows[j])<0}
            remain.difference_update(attach)
            ids.extend(sorted(attach))
        out.append((len(ids),rank([rows[i] for i in ids])))
    return tuple(sorted(out))

def cliques(adj, c, got=()):
    if len(got)>=6:
        yield got
    if len(got)==8:
        return
    for i in sorted(c):
        yield from cliques(adj,c & adj[i],got+(i,))

v=[a for a in product((-1,0,1),repeat=4) if any(a)]
adj=[{j for j in range(i+1,len(v)) if dot(a,v[j])<=0} for i,a in enumerate(v)]
out=Counter(shape([v[i] for i in c]) for c in cliques(adj,set(range(len(v)))))
for shp,num in sorted(out.items()):
    h=sum(p for p,_ in shp)
    s=sum(p!=q for p,q in shp)
    reg=sum(p for p,q in shp if p==q)
    assert s>=h-4 and 2*s<=h
    if h==8:
        assert shp==((2,1),)*4
    if h==7:
        assert shp in (((2,1),(2,1),(3,2)),((1,1),(2,1),(2,1),(2,1)))
    if h==6:
        assert s in (2,3) and reg<=2
    print(h,shp,num)
print("PASS",sum(out.values()),"exact finite six-, seven-, and eight-ray subsets")
