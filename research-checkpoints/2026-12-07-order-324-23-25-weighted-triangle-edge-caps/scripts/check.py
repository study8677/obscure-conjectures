"""Verify weighted endpoint degree caps in the host census."""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from math import comb
from pathlib import Path
import json,runpy
P=Path(__file__).resolve().parents[1]
R=runpy.run_path(str(P.parent/'2026-12-07-order-324-23-25-critical-leaf-packing/scripts/check.py'))['S']
def cap(v,k):
    t=13 if v>=26 else 14
    return k if t<k<=17 else t if k>=t else t-1
def generic(d,e):
    h=d+e-2;l=25-h
    return l>=0 and d*e<=145 and comb(d-1,2)+comb(e-1,2)+l*(min(d-1,9)+min(e-1,9))+comb(l,2)>=156+h
product=max(d*e for d in range(1,18) for e in range(1,18) if generic(d,e))
assert product==132
def ok(d,e,L,k):
    h=d+e-2;l=25-h
    if not generic(d,e):return False
    def cost(d,k):
        if d<L:return l*(d-1)
        if k<d or (d>=L+10 and k!=d):return None
        u=min(d-1,L-1)
        return l*u+min(l,k-d)*(min(d-1,9)-u)
    x,y=cost(d,k),cost(e,27-k)
    return x is not None and y is not None and comb(d-1,2)+comb(e-1,2)+x+y+comb(l,2)>=156+h
@lru_cache(None)
def allowed(L,k):
    return {d:max((e for e in range(1,18) if ok(d,e,L,k)),default=0) for d in range(1,18)}
def test(a,b,p,N,k):
    if N*N>product*a*b:return False
    v=a+b;L=4 if v>=26 else 5
    A=min(b,cap(v,k));B=min(a,cap(v,27-k))
    same=allowed(L,k);other=allowed(L,27-k)
    return any(
               N<=x*min(y,same[x])+(b-x)*y and N<=y*min(x,other[y])+(a-y)*x
               for x in range((N+a-1)//a,A+1) for y in range((N+b-1)//b,B+1))
bad=[z for z in R if not test(*z)]
out=dict(input=len(R),excluded=len(bad),remaining=len(R)-len(bad),edge_degree_product=product,
         exclusions_by_smaller_side=dict(sorted((str(a),n)for a,n in Counter(z[0] for z in bad).items())),
         excluded_sha256=sha256(json.dumps(sorted(bad),separators=(',',':')).encode()).hexdigest())
assert out==json.loads((P/'certificates/census.json').read_text()),out
print(out)
print('PASS: weighted triangle endpoint caps')
