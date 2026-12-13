#!/usr/bin/env python3
"""Construct and exactly verify the two maximum-codimension Gram profiles."""
from fractions import Fraction as Q
from itertools import combinations
import json

def rows(k,triangle):
    n=k+21
    def e(i,s=1):
        return tuple(Q(s) if j==i else Q(0) for j in range(n))
    def xy(a,b):
        return (a,b)+(Q(0),)*(n-2)
    if triangle:
        yield 0,xy(Q(1),Q(0))
        yield 0,xy(Q(-3,5),Q(4,5))
        yield 0,xy(Q(-3,5),Q(-4,5))
        for i in range(2,k+11):
            yield i-1,e(i)
            yield i-1,e(i,-1)
    else:
        yield 0,e(0)
        for i in range(1,k+11):
            yield i,e(i)
            yield i,e(i,-1)

def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))

def rank(vectors):
    a=[list(x) for x in vectors]
    r=0
    for c in range(len(a[0])):
        p=next((i for i in range(r,len(a)) if a[i][c]),None)
        if p is None: continue
        a[p],a[r]=a[r],a[p]
        for j in range(r+1,len(a)):
            if a[j][c]:
                t=a[j][c]/a[r][c]
                a[j]=[y-t*x for x,y in zip(a[r],a[j],strict=True)]
        r+=1
    return r

fixtures=[]
for k in (3,4,11):
    for t in (False,True):
        config=list(rows(k,t))
        vectors=[v for _,v in config]
        assert len(vectors)==2*k+21 and len(set(vectors))==len(vectors)
        assert all(dot(v,v)==1 for v in vectors)
        comparisons=0
        for (i,x),(j,y) in combinations(config,2):
            d=dot(x,y)
            assert (i==j and d<0) or (i!=j and d==0)
            comparisons+=1
        grouped={}
        for i,x in config:
            grouped.setdefault(i,[]).append(x)
        singular=0
        for V in grouped.values():
            d=len(V)
            q=rank(V)
            if d==1:
                assert q==1 and not t
                continue
            assert q==d-1
            w={2:(Q(1,2),Q(1,2)),3:(Q(3,8),Q(5,16),Q(5,16))}[d]
            assert all(v>0 for v in w) and sum(w)==1
            assert all(sum(a*b for a,b in zip(w,col,strict=True))==0 for col in zip(*V,strict=True))
            singular+=1
        rank_total=rank(vectors)
        assert rank_total==k+11 and (k+21)-rank_total==10 and singular==k+10
        fixtures.append(dict(k=k,case='singular_triple' if t else 'regular_singleton',
                             vectors=len(vectors),unordered_dot_checks=comparisons,
                             rank=rank_total,codimension=10))
print(json.dumps(dict(scope='exact finite static configurations only; no high-SNR perturbation or limit',
                      cases=fixtures),indent=2,sort_keys=True))
