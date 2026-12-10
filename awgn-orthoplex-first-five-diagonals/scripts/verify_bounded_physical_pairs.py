#!/usr/bin/env python3
"""Reproduce exact finite fixtures for the physical paired-code reduction.

Generate rational unit code pairs independently by stereographic normalization.
Some shifts include the other internal axes (order T^-2), so the cross terms
do not collapse to identical site scores. Verify all four sign formulas, the
sharp pair-specific cap, and the ordered-site tangent count for a fixed triple
chosen using *limit* planar scores. This is a fixture test, not a proof of the
unbounded midpoint case or of an AWGN decoding theorem.
"""
from fractions import Fraction as Q
from itertools import combinations
from random import Random


def add(a,b,d=1):
    return [x+d*y for x,y in zip(a,b,strict=True)]


def scale(q,a):
    return [q*x for x in a]


def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))


def stereo(e,u):
    assert dot(e,u)==0 and dot(e,e)==1
    p=dot(u,u)
    return scale(1/(1+p),add(scale(1-p,e),u,2))


def check():
    rng=Random(3400315)
    es=list(combinations(range(5),2))
    basis=[[Q(i==j) for j in range(7)] for i in range(5)]
    fixtures=0
    dots=0
    caps=0
    biggest=0
    for trial in range(110):
        limits=[[Q(0)]*5+[Q(rng.randrange(-8,9),rng.randrange(1,6)) for _ in range(2)]
                for _ in range(5)]
        selected=sorted(es,key=lambda e:dot(limits[e[0]],limits[e[1]]),reverse=True)[:3]
        assert sum(dot(limits[i],limits[j]) for i,j in selected)>=0
        displ=[[[Q(rng.randrange(-5,6),7) if j!=i else Q(0) for j in range(5)]+[Q(0)]*2
                for _ in (1,-1)] for i in range(5)]
        for T in map(Q,(12,28,93,271)):
            unit=[[stereo(scale(sign,basis[i]),
                          add(scale(1/(2*T),limits[i]),displ[i][a],1/(T*T)))
                   for a,sign in enumerate((1,-1))] for i in range(5)]
            center=[scale(Q(1,2),add(u,v)) for u,v in unit]
            axis=[scale(Q(1,2),add(u,v,-1)) for u,v in unit]
            assert all(dot(u,u)==dot(v,v)==1 for u,v in unit)
            assert all(dot(c,a)==0 for c,a in zip(center,axis,strict=True))
            raw={(i,j,p,q):T*T*dot(unit[i][p],unit[j][q])
                 for i,j in es for p in range(2) for q in range(2)}
            K=max(raw.values())
            for i,j in es:
                C=T*T*dot(center[i],center[j])
                A=T*T*dot(center[i],axis[j])
                B=T*T*dot(axis[i],center[j])
                D=T*T*dot(axis[i],axis[j])
                for p,P in enumerate((1,-1)):
                    for q,Qq in enumerate((1,-1)):
                        assert raw[i,j,p,q]==C+Qq*A+P*B+P*Qq*D
                        dots+=1
                assert abs(A)<=K-C and abs(B)<=K-C and abs(D)<=K-C
                caps+=3
            R=sum(raw[i,j,p,q] for i,j in selected for p in range(2) for q in range(2))
            C=T*T*sum(dot(center[i],center[j]) for i,j in selected)
            assert 2*R==8*C
            tangent=2*sum(max(Q(0),1+v) for v in raw.values())
            assert tangent>=24+8*C
            biggest=max(biggest,abs(C-sum(dot(limits[i],limits[j]) for i,j in selected)))
            fixtures+=1
    print(f"PASS {fixtures} physical pair fixtures; {dots} sign identities and {caps} sharp slack checks")


if __name__=='__main__':
    check()
