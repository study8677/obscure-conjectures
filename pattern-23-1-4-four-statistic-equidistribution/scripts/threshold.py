#!/usr/bin/env python3
"""Explore threshold refinements of forest right-record statistic."""
from callan import *
from sys import argv
def rc(p,c):
    return sum(x>c and all(x>y for y in p[i+1:]) for i,x in enumerate(p))
def wc(t,c,root=True):
    """Tree/forest contributions, with first leaf's predecessor set to c."""
    ls=leaves(t)
    if not ls: return 0
    if root:
        # Treat the tree as an attached subtree: root gets label rank 1.
        c-=1
    val=int(root and (len(t)>1 or c<0))
    for x,C in nodes(t):
        if len(C)>1: val+=1
        if len(C)==1:
            a=leaves(C)[0]; j=ls.index(a)
            val+= x>(ls[j-1] if j else c)
    return val
def probe(n):
    H=[Counter() for _ in range(6)]; J=[Counter() for _ in range(6)]
    for p in permutations(range(1,n+1)):
        if not av_p(p):continue
        t=psi(p);u=theta(t)
        for c in range(1+min(leaves(t))):
            r=rc(p,c); z=wc(t,c)
            a=tuple(sorted(pathstats(t))); f=leaves(t); d=len(t)
            groups=[(c,), (c,d,f), (c,d,f,a)]
            for i,g in enumerate(groups):
                H[i][g,r]+=1;J[i][g,z]+=1
        for c in range(min(leaves(u))):
            r=rc(p,c);z=wc(u,c,False)+1
            f=leaves(u);d=len(u)
            for i,g in enumerate([(c,), (c,d), (c,d,f)],3):
                H[i][g,r]+=1;J[i][g,z]+=1
    print(n,[sum((h-j).values()) for h,j in zip(H,J)],flush=True)
    return [next(iter((h-j).items()),None) for h,j in zip(H,J)]
if __name__=='__main__':
 for n in range(1,int(argv[1])+1):
    x=probe(n)
    if any(x): print(x,flush=True)
