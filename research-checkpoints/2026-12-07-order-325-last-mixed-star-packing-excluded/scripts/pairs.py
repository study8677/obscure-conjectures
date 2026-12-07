from fractions import Fraction as F
from itertools import permutations
from functools import lru_cache

@lru_cache(None)
def subsets_perm(y):return tuple(set(permutations(y)))

@lru_cache(None)
def local(t,a,b):
    if min(a,b)==0:
        return (F(0),)
    if t<4:
        n=(7,9,11,13)[t]
        return tuple(F(k)-F(a*b,n+1) for k in range(max(0,a+b-n),min(a,b)+1))
    if a==b==1:
        return (F(1),)
    if a!=b:
        return (F(1,2),)
    k=t
    return tuple(F(k+1-2*d,4) for d in range(k+1))

@lru_cache(None)
def group(t,a,b):
    out=set()
    for z in subsets_perm(b):
        v={F(0)}
        for x,y in zip(a,z,strict=True):
            v={i+j for i in v for j in local(t,x,y)}
        out.update(v)
    return out

def compatible(groups,R,d,x,ss,y,tt):
    a=1-sum(x[1:d]);b=1-sum(y[1:d])
    cent=a*b/R if R else F(0)
    delta=(3-x[0]-(a*a/R if R else 0))*(3-y[0]-(b*b/R if R else 0))
    assert delta>=0
    for A in ss:
        for B in tt:
            v={F(0)}
            for (t,_),xx,yy in zip(groups,A,B,strict=True):
                v={i+j for i in v for j in group(t,xx,yy)}
            if any((g-i-cent)**2<=delta for i in v for g in (0,1)):
                return True
    return False
