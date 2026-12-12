#!/usr/bin/env python3
"""Exact transposition checks, plus an obstruction to unconditioned induction."""
from collections import Counter
from compositions import children,grow
from sys import argv

def trunc(b,k):
    out=[]
    for x in b:
        if k<x:
            return tuple(out+[1]*k)
        out.append(x)
        k-=x
        if not k:
            break
    return tuple(out)

def cut_pairs(b):
    r=len(b)
    for i,x in enumerate(b):
        for d in range(x):
            yield i+d,r-i
    yield r,0

def cut_hist(D,t):
    out=Counter()
    for b,multiplicity in D.items():
        if sum(b)>=t:
            for x,y in cut_pairs(trunc(b,sum(b)-t)):
                out[x,y]+=multiplicity
    return out

def transpose(C):
    return Counter({(y,x):m for (x,y),m in C.items()})

def shifted_from_cuts(C):
    return Counter({(x+1,y+1):m for (x,y),m in C.items()})

def after_hist(D,t):
    C=Counter()
    for b,w in D.items():
        if b and sum(b)-b[0]>=t:
            C[b[0],len(trunc(b,sum(b)-t))]+=w
    return C

if __name__=='__main__':
    D=Counter({():1})
    for n in range(1,int(argv[1])+1 if len(argv)>1 else 17):
        E=grow(D)
        for t in range(n+1):
            C=cut_hist(D,t)
            G=after_hist(E,t)
            assert G==shifted_from_cuts(C),(n,t)
            assert G==transpose(G),(n,t)
        print(n,len(E),sum(E.values()),'all joint cuts symmetric',flush=True)
        D=E
    bad=Counter([(2,1,2),(1,2,1,1),(1,1,2,1)])
    assert all(cut_hist(bad,t)==transpose(cut_hist(bad,t)) for t in range(6))
    ch=grow(bad)
    A=cut_hist(ch,0); B=transpose(A)
    assert {k:A[k]-B[k] for k in A.keys() | B.keys() if A[k]!=B[k]}=={(2,3):1,(3,2):-1}
    print('obstruction: all six slices symmetric, but one-step (2,3) minus (3,2) = 1',flush=True)
