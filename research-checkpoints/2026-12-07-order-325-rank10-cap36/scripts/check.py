#!/usr/bin/env python3
"""Replay shape degree arithmetic and exact singleton-group triangle envelopes."""
from itertools import combinations, product
from math import comb, isqrt

cases = [
    (18,[5,5,4,4,6,6,6],[(0,2),(2,3),(3,1)],False, [242,313]),
    (16,[4]*5+[6]*2,[(i,(i+1)%5) for i in range(5)],True, [249,326]),
]
pairs=list(combinations(range(7),2))
gap=lambda a,b: max(0,(a*b-isqrt(a*b*(4-a)*(4-b))+1)//2)
for L,B,K in [(32,488,14),(36,684,18)]:
    check=95+10+15+6*(L-22)+comb(L-20,2)
    assert check<(B+20)//2
    print(f"{L=} (e,q)=(20,17) upper={check}")
for e,D,edges,extra_test,expected in cases:
    subsets=[[x for x in combinations(edges,k)] for k in range(len(edges)+1)]
    geom=sum(comb(d,2) for d in D)
    for case,(L,B,K) in enumerate([(32,488,14),(36,684,18)]):
        N=L-e
        result=-1
        for groups in product(range(5),repeat=7):
            kzs=N-sum(groups)
            if not 0<=kzs<=len(edges)+1:
                continue
            sg=sum(gap(groups[i],groups[j]) for i,j in pairs)
            static=geom+sum(a*d for a,d in zip(groups,D))+comb(N,2)-sg
            for z in range(2):
                k=kzs-z
                if not 0<=k<=len(edges):
                    continue
                for selected in subsets[k]:
                    T=static
                    extra=0
                    for i,j in selected:
                        W=D[i]+D[j]
                        allocated=sum(max(0,a-1) for t,a in enumerate(groups) if t not in (i,j))
                        T+=W-allocated
                        if extra_test:
                            extra+=max(0,N-1-(K+3-W)-allocated)
                    T-=(extra+1)//2
                    result=max(result,T)
        assert result==expected[case] and result<(B+e)//2
        print(f"{L=} {e=} upper={result} required={(B+e)//2}")
