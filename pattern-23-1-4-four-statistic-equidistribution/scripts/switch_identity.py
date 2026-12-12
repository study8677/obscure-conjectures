#!/usr/bin/env python3
"""Exact polynomial switch replay using three independent constructions."""
from collections import Counter
from itertools import permutations
from sys import argv

def internal(s, p=0):
    y=Counter()
    for (k,q,m),a in s.items():
        if not k: continue
        y[k,q+1,m | (1<<p if p else 0)]+=a
        if k>1:y[k,q,m]+=a*(k-1)
        for j in range(1,k):y[j,q+1,m]+=a*j
    return y

def leaf(s):
    return Counter({(k+1,q,m):a for (k,q,m),a in s.items()})

def pivot(s):
    y=Counter()
    for (k,q,m),a in s.items():
        for j in range(1,k+1):y[j,q+1,m]+=a
        y[k+1,q+(k==0),m]+=a
    return y

def switched_pair(n,C):
    x=Counter({(0,0,0):1}); y=Counter()
    hi=min(C)
    for p in range(n,1,-1):
        if p in C:
            y=leaf(y)+pivot(x)
            x=leaf(x)
        else:
            x=internal(x,p if p<hi else 0)
            y=internal(y,p if p<hi else 0)
        assert y==internal(x)
    if 1 in C:
        x=leaf(x); y=x.copy()
    else:
        x=internal(x,1)
        y=Counter({(k,q,m|(2 if k==1 else 0)):a for (k,q,m),a in y.items()})
    def collapse(s):
        z=Counter()
        for (k,q,m),a in s.items():z[q+1,m]+=a
        return z
    u,v=collapse(x),collapse(y)
    assert u==v,(n,C,u,v)
    return u

def literal(n):
    from callan import psi,theta,leaves,intrinsic
    from bcode import av_p
    from threshold import rc
    source={};target={};pulled={}
    for p in permutations(range(1,n+1)):
        if not av_p(p): continue
        t=psi(p);u=theta(t); c=leaves(u); d=c[0]
        a=0;v=t;r=0
        while v:
            if len(v)==1 and r+1<d:a|=1<<(r+1)
            r,v=v[0]
        b=0;v=u
        while v:
            r,v=v[0]
            if len(v)==1 and r<d:b|=1<<r
        mask=sum(1<<x for i,x in enumerate(p) if x<d and all(x>z for z in p[i+1:]))
        source.setdefault(c,Counter())[intrinsic(t),a]+=1
        target.setdefault(c,Counter())[intrinsic(u),b]+=1
        pulled.setdefault(c,Counter())[rc(p,0),mask]+=1
    for c in source:
        w=switched_pair(n,c)
        assert source[c]==target[c]==pulled[c]==w
    return len(source)

if __name__=='__main__':
    a=int(argv[1]) if len(argv)>1 else 12
    b=int(argv[2]) if len(argv)>2 else 8
    for n in range(1,a+1):
        total=classes=0
        for mask in range(1<<(n-1)):
            C={j for j in range(1,n) if mask>>(j-1)&1}|{n}
            w=switched_pair(n,C)
            total+=sum(w.values())
            classes+=bool(w)
        if n<=b: assert classes==literal(n)
        print(n, 1<<(n-1), classes, total, flush=True)
