#!/usr/bin/env python3
"""Exact finite odd-order chord-pair discriminants in Z[x]/Phi_n(x)."""
from collections import Counter
from functools import cache
from itertools import combinations
import json

def monic_div(p, q):
    """Return quotient and remainder in ascending coefficient order."""
    p = p[:]
    k = len(q)-1
    quotient = [0]*max(0,len(p)-k)
    for e in range(len(p)-1,k-1,-1):
        u = p[e]
        quotient[e-k] = u
        for j,c in enumerate(q):
            p[e-k+j] -= u*c
    return quotient,p[:k]

@cache
def cyclo(n):
    p = [-1]+[0]*(n-1)+[1]
    for d in range(1,n):
        if n%d == 0:
            p,r = monic_div(p,cyclo(d))
            assert not any(r)
    return p

def tally(n):
    phi = cyclo(n)
    r = [monic_div([0]*i+[1],phi)[1] for i in range(n)]
    # Remainders for low exponents are padded explicitly.
    for v in r:
        v.extend([0]*(len(phi)-1-len(v)))
    def mul(a,b):
        c = Counter()
        for i,x in a.items():
            for j,y in b.items():
                c[(i+j)%n] += x*y
        return c
    def norm(a):
        return mul(a,Counter({(-i)%n:c for i,c in a.items()}))
    def pol(*terms):
        q=Counter()
        for i,c in terms:
            q[i] += c
        return q
    pairs=list(combinations(range(n),2))
    data={p:(pol((p[0],1),(p[1],1)), norm(pol((p[0],1),(p[1],-1)))) for p in pairs}
    counts=Counter()
    for length in range(1,n//2+1):
        A,r2=data[0,length]
        for i,j in pairs:
            if (i,j)==(0,length):
                continue
            # The two diametrical pairs in an even fixture can be the same carrier.
            if length*2==n==2*(j-i):
                counts["duplicate_diameter_skips"]+=1
                continue
            B,s2=data[i,j]
            V=A.copy();V.subtract(B)
            Q=r2.copy();Q.update(s2);Q.subtract(norm(V))
            Q=Counter({e:c for e,c in Q.items() if c})
            gap=Counter({e:4*c for e,c in mul(r2,s2).items()})
            gap.subtract(mul(Q,Q))
            v=[0]*(len(phi)-1)
            for e,c in gap.items():
                if c:
                    for k,x in enumerate(r[e]):
                        v[k]+=c*x
            counts["pairs"]+=1
            if not any(v):
                counts["zero_discriminants"]+=1
                if length!=(i+j)%n:
                    counts["zero_with_different_product"]+=1
    return dict(n=n,pairs=counts["pairs"],duplicate_diameter_skips=counts["duplicate_diameter_skips"],
                zero_discriminants=counts["zero_discriminants"],
                zero_with_different_product=counts["zero_with_different_product"])

if __name__=="__main__":
    odd=[tally(n) for n in range(3,42,2)]
    assert all(z["pairs"]>0 and z["zero_discriminants"]==0 and z["duplicate_diameter_skips"]==0 for z in odd)
    even=[tally(n) for n in (4,6,8,12)]
    assert any(z["zero_discriminants"]>0 for z in even)
    print(json.dumps(dict(odd_orders=odd,odd_pair_checks=sum(z["pairs"] for z in odd),
          even_fixtures=even),sort_keys=True,indent=2))
