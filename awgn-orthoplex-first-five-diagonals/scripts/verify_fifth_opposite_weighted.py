#!/usr/bin/env python3
"""Exact rational fifth-diagonal opposite-ray fixtures (static, not a limit proof)."""
from fractions import Fraction as Q
from itertools import combinations, product
from collections import Counter
from random import Random
from verify_fifth_triangle_finite_sides import bases
from verify_fifth_weighted_frame import dot, mix
from verify_general_one_two_rays import kept_half_plane

def run(k,p,flip,mode,rng):
    T=Q(p**3)
    t1,t2=(Q(rng.randrange(-14,15),5) for _ in range(2)) if mode=="bounded" else (Q(p),Q(p))
    vals=[Q(rng.randrange(-9,10),3) if mode=="bounded" else Q(-rng.randrange(0,9),3) for _ in range(k)]
    vec=[(Q(p),t1),(-Q(2*p),t2)]+[(Q(0),x) for x in vals]
    if flip:
        pos=k+1
        vec[0],vec[pos]=vec[pos],vec[0]
        orig=[pos,1]+list(range(2,k+1))+[0]
    else:
        orig=list(range(k+2))
    blocks=[]
    z=[]
    for j,b in enumerate(bases(k+2)):
        x,y=(q/(2*T) for q in vec[j])
        u=x*x+y*y
        s=(1-u)/(1+u)
        tail=(2*x/(1+u),2*y/(1+u))
        vs=[tuple(s*v for v in b)+tail for b in b]
        assert all(dot(v,v)==1 for v in vs)
        w=(Q(3,8),Q(5,16),Q(5,16)) if j==0 else (Q(1,2),Q(1,2))
        z.append(tuple(T*x for x in mix(vs,w)))
        blocks.append(vs)
    a,b,*F=orig
    la,lb=z[a][-2],z[b][-2]
    assert la>0 and lb<0
    a0=-lb/(la-lb)
    A=mix([z[a],z[b]],[a0,1-a0])
    assert A[-2]==0
    finite=[z[i][-1] for i in F]
    target=4*k*(k-1)
    if mode=="divergent":
        assert all(A[-1]*f<=0 for f in finite)
        P=list(combinations(F,2))
        assert sum(dot(z[i],z[j]) for i,j in P)>=0
    else:
        S=kept_half_plane([(Q(0),s) for s in [A[-1]]+finite])
        N=[None]+F
        P=[]
        for i,j in S:
            x,y=N[i],N[j]
            if x is None:
                x=max((a,b),key=lambda h:dot(z[h],z[y]))
                assert dot(z[x],z[y])>=dot(A,z[y])
            if y is None:
                y=max((a,b),key=lambda h:dot(z[x],z[h]))
                assert dot(z[x],z[y])>=dot(A,z[x])
            P.append((x,y))
        assert sum(dot(z[i],z[j]) for i,j in P)>=0
    assert len(P)*8==target and len({tuple(sorted(v)) for v in P})==len(P)
    energy=sum(2*max(Q(0),1+T*T*dot(x,y)) for i,j in P for x,y in product(blocks[i],blocks[j]))
    assert energy>=target
    return sum(2*len(blocks[i])*len(blocks[j]) for i,j in P)

def main():
    rng=Random(72030891)
    totals=Counter()
    for k,p,flip,mode in product(range(3,9),(3,11,31),(False,True),("bounded","divergent")):
        totals["codes"]+=1
        totals["ordered terms"]+=run(k,p,flip,mode,rng)
    print("PASS opposite weighted fixtures:", dict(totals))

if __name__=="__main__":
    main()
