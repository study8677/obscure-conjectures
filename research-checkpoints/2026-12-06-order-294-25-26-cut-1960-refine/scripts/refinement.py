from itertools import product,combinations
from functools import lru_cache
from collections import Counter
from fractions import Fraction as F
import sys,warnings
from next1960_projection import group_cap
layouts=list(product(((2,2),(4,)),repeat=2))
hs=(7,9,11,13)
low_hist=[(8,12,90,62),(8,13,88,63)]
@lru_cache(None)
def cap(D,t):return group_cap(D,t)

def columns(a,b):
    K=[(r,F(r*(12-r),12))for r in range(12)]
    Ex=[(0,F(0)),(5,F(3,2)),(10,F(1))]
    sizes=[11,11,10,10]+[12*t for t in a]+[8*t for t in b]
    lambdas=[12,12,10,10]+[14]*len(a)+[10]*len(b)
    vals=[K,K,Ex,Ex]+[cap(12,t)for t in a]+[cap(8,t)for t in b]
    Q=[]
    def rec(i,N,H,R):
        if N>3 or H>13:return
        if i==len(vals):
            if H in hs:Q.append((H,*R))
            return
        for r,e in vals[i]:rec(i+1,N+e,H+r,(*R,r))
    rec(0,F(0),0,())
    return Q,sizes,lambdas

def matrix(a,b):
    P,m,ev=columns(a,b);k=len(m)
    A=[[r[i+1]for r in P]for i in range(k)]+[[int(r[0]==h)for r in P]for h in hs]
    b0=[m[i]*(28-ev[i])for i in range(k)]
    E=k+len(hs)
    out=[]
    for c in product((-1,0,1),repeat=k):
        nnz=sum(x!=0 for x in c)
        if not nnz or next(x for x in c if x)!=1:continue
        norm=sum(n*l*x*x for n,l,x in zip(m,ev,c))
        diag=sum(n*l*l*x*x for n,l,x in zip(m,ev,c))
        dc=sum(n*x for n,x in zip(m,c))
        j=[294*sum(x*t for x,t in zip(c,r[1:]))**2 for r in P]
        out.append((nnz,j,294*(25*norm-diag)+84*dc*dc))
        out.append((nnz,[-v for v in j],294*(diag-7*norm)-588*dc*dc))
    return A,b0,E,out,P

