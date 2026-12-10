#!/usr/bin/env python3
"""Exact static positive-spanning triangular-anchor AWGN fixtures."""
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random
from verify_fifth_triangle_finite_sides import bases
from verify_fifth_weighted_frame import dot,mix

def det(a,b):
    return a[0]*b[1]-a[1]*b[0]

def fixture(k,p,tri,seed):
    rng=Random(seed)
    T=Q(p**3)
    r=k+2
    rays=[(Q(p),Q(0)),(-Q(p),Q(p)),(-Q(p),-Q(p))]+[(Q(0),Q(0))]*(r-3)
    order=list(range(r))
    if not tri:
        order[0],order[-1]=order[-1],order[0]
    blocks=[]
    centers=[]
    for i,v in enumerate(bases(r)):
        x,y=(q*rng.choice((1,2,3))/(2*T) for q in rays[order[i]])
        # Preserve the antipodal-independent spanning wedge: qx,qy are positive scalings.
        u=x*x+y*y
        s=(1-u)/(1+u)
        tail=(2*x/(1+u),2*y/(1+u))
        vs=[tuple(s*q for q in b)+tail for b in v]
        assert all(dot(q,q)==1 for q in vs)
        w=(Q(3,8),Q(5,16),Q(5,16)) if i==0 else (Q(1,2),Q(1,2))
        blocks.append(vs)
        centers.append(tuple(T*q for q in mix(vs,w)))
    H=[order.index(i) for i in range(3)]
    F=[i for i in range(r) if i not in H]
    a,b,c=[centers[i][-2:] for i in H]
    d=[det(b,c),det(c,a),det(a,b)]
    assert all(x>0 for x in d)
    alpha=[q/sum(d) for q in d]
    assert all(q==0 for q in mix([centers[i] for i in H],alpha))
    assert all(q==0 for i in F for q in centers[i])
    P=list(combinations(F,2))+[(H[0],i) for i in F]
    assert len(P)*8==4*k*(k-1)
    assert len(P)==len({tuple(sorted(e)) for e in P})
    score=sum(2*max(Q(0),1+T*T*dot(x,y)) for i,j in P for x,y in product(blocks[i],blocks[j]))
    assert score>=4*k*(k-1)
    return sum(2*len(blocks[i])*len(blocks[j]) for i,j in P)

def main():
    tests=list(product(range(3,10),(5,11,31),(False,True)))
    terms=sum(fixture(k,p,tri,j+33067) for j,(k,p,tri) in enumerate(tests))
    print(f"PASS {len(tests)} positive-spanning rational codes, {terms} selected ordered site terms")

if __name__=="__main__":
    main()
