#!/usr/bin/env python3
"""A238822 even-parameter check. Exact integer cyclotomic residues; no floating point."""
from collections import Counter
import argparse
from functools import cache
from sympy import cyclotomic_poly, Poly, Symbol

@cache
def powers(m):
    x=Symbol('x')
    poly=Poly(cyclotomic_poly(m,x),x)
    deg=poly.degree()
    coefficients=[int(poly.nth(i)) for i in range(deg)]
    z=(1,)+(0,)*(deg-1)
    A=[]
    for _ in range(m):
        A.append(z)
        q=z[-1]
        z=tuple(v-q*c for v,c in zip((0,)+z[:-1],coefficients))
    assert z==A[0]
    return A

def partitions(m,triple):
    """Test 2+2+2 and 3+3 in the exact six-root multiset."""
    S=Counter(a % m for r in triple for a in (r,-r))
    pairs=all(v==S[(k+m//2)%m] for k,v in S.items())
    c=m//3
    cyc=all(v==S[(k+c)%m]==S[(k+2*c)%m] for k,v in S.items())
    return 'both' if pairs and cyc else 'pairs' if pairs else 'triangles' if cyc else 'exceptional'

def check(n, details=False):
    assert n>0 and n%2==0
    m=6*n
    A=powers(m)
    def radius(r):
        return tuple(a+b for a,b in zip(A[r],A[-r]))
    outcomes=[]
    for p in (0,1):
        D=list(range(2 if p==0 else 1,3*n,2))
        rs={r:radius(r) for r in D}
        neg={tuple(-x for x in rs[r]):r for r in D}
        assert len(neg)==len(D)
        eligible=0;collapsed=Counter();samples=[]
        for r in D:
            for s in D:
                if not 2*n<=r+s<=4*n: continue
                lo=max(1,2*n-r,2*n-s);hi=min(3*n-1,4*n-r,4*n-s)
                lo += (p-lo)%2
                if hi<lo: continue
                eligible += 1+(hi-lo)//2
                t=neg.get(tuple(a+b for a,b in zip(rs[r],rs[s])))
                if t is not None and lo<=t<=hi:
                    k=partitions(m,(r,s,t));collapsed[k]+=1
                    if details and k=='exceptional':samples.append((r,s,t))
        outcomes.append((eligible,collapsed,samples))
    result=(n//2)*sum(e-sum(c.values()) for e,c,_ in outcomes)
    k=n//2
    claimed=k*((n+1)**3-9*n+5-12*(n%5==0))
    assert result==claimed,(n,result,claimed,outcomes)
    return result,outcomes

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--through',type=int,default=64)
    ap.add_argument('--details',action='store_true')
    a=ap.parse_args()
    for n in range(2,a.through+1,2):
        result,parts=check(n,a.details)
        print(n,result,*(f'{e}:{dict(c)}'+(f':{ss}' if ss else '') for e,c,ss in parts),flush=True)
