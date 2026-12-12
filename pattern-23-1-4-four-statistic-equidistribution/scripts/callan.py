#!/usr/bin/env python3
"""Source's Psi and a tree statistic equivalent to inversion strict right minima."""
from functools import lru_cache
from itertools import permutations
from collections import Counter
from bcode import av_p

def relabel(ts,f):
    return tuple((f(x),relabel(cs,f)) for x,cs in ts)

def nodes(ts):
    for x,cs in ts:
        yield x,cs
        yield from nodes(cs)

def leaves(ts):
    return tuple(x for x,cs in nodes(ts) if not cs)

@lru_cache(None)
def theta(T):
    n=sum(1 for _ in nodes(T))
    if n==0: return T
    if T[-1][0]==n:
        return ((1,()),)+relabel(T[:-1],lambda x:x+1)
    i=next(i for i,(x,cs) in enumerate(T) if x==1)
    C=T[i][1]
    if C:
        S=theta(relabel(T[:i]+C+T[i+1:],lambda x:x-1))
        S=relabel(S,lambda x:x+1)
        return S[:i]+((1,S[i:i+len(C)]),)+S[i+len(C):]
    assert i==0
    Q=theta(relabel(T[1:],lambda x:x-1))
    Q=((2,()),)+relabel(Q,lambda x:x+(x!=1))
    j=next(j for j,(x,cs) in enumerate(Q) if x==1)
    X=Q[j-1]; C=Q[j][1]
    assert j>=1 and C
    return Q[:j-1]+((1,(X,)+C[:-1]),C[-1])+Q[j+1:]

def std(w):
    rank={v:i for i,v in enumerate(sorted(w),1)}
    return tuple(rank[v] for v in w)

@lru_cache(None)
def psi(p):
    if not p: return ()
    i=p.index(1); L,R=p[:i],p[i+1:]
    U=relabel(theta(psi(std(R))),lambda x:sorted(R)[x-1]-1)
    V=relabel(psi(std(L)),lambda x:sorted(L)[x-1]-1)
    return attach(U,V,len(p))

def attach(U,V,n):
    # V from Psi(L) has old root 0 and |L| positive labels. Its old root,
    # on attaching, becomes the smallest L rank; all old positive labels
    # move up one position within the L label list; the final label is n.
    if not V: return U+((n,()),)
    labels=sorted(x for x,_ in nodes(V))+[n]
    ranks=dict(zip(labels,labels[1:]))
    return U+((labels[0],relabel(V,ranks.__getitem__)),)

def intrinsic(T):
    if not T: return 0
    ls=leaves(T)
    return 1+sum(len(C)>=2 or (len(C)==1 and leaves(C)[0]==next(y for y in ls if y>x))
                 for x,C in nodes(T) if C)

def treecode(T):
    if not T: return ()
    i=next(i for i,(x,cs) in enumerate(T) if x==1)
    C=T[i][1]
    e=treecode(relabel(T[:i]+C+T[i+1:],lambda x:x-1))
    zeros=[j for j,x in enumerate(e) if x==0]
    if C:
        b=len(C); a=len(zeros)-b-i # zero-indexed optional zero
        assert 0<=a<=len(zeros)-b
        selected={zeros[a],*(zeros[-(b-1):] if b>=2 else ())}
    else:
        assert i==0
        selected=set()
    return (0,)+tuple(x+1 if x else int(j in selected) for j,x in enumerate(e))

def pathstats(T):
    out=[1] if T else []
    while T:
        x,T=T[-1]
        if T: out.append(x+1)
    return set(out)

if __name__=='__main__':
    from sys import argv
    from bcode import av_i,signature
    first=None
    for n in range(1,int(argv[1])+1):
        A=Counter(); B=Counter(); H=0; J=0
        for p in permutations(range(1,n+1)):
            if not av_p(p): continue
            T=psi(p); e=treecode(T); m=intrinsic(T)
            z,d,r,b=signature(e)
            assert tuple(sorted(leaves(T)))==leaves(T)
            assert av_i(e) and r and len(r)==m
            assert pathstats(T)==set(d)=={x for j,x in enumerate(p) if all(x<y for y in p[:j])}
            assert len(z)==sum(all(x<y for y in p[j+1:]) for j,x in enumerate(p))
            assert len(b)==sum(x<y for x,y in zip(p,p[1:]))
            assert min(leaves(T))==min((y-1 for x,y in zip(p,p[1:]) if x<y),default=n)
            rm=sum(all(x>y for y in p[j+1:]) for j,x in enumerate(p))
            A[len(z),d,rm,len(b)]+=1
            B[len(z),d,m,len(b)]+=1
            H+=1; J+=rm!=m
            if rm!=m and first is None: first=(p,T,e,rm,m)
        assert A==B
        print(n,H,J,first,flush=True)
