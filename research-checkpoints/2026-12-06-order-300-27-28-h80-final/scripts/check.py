from fractions import Fraction as F
from math import comb
def parts(n,lo=1):
    if not n:yield ();return
    for k in range(lo,n+1):
        for x in parts(n-k,k):yield k,*x
def low_bounds(s,own):
    W=s*((59 if own else 39)-s)
    lower=[]
    for n3 in range(comb(s,2)//3+1):
        n2=comb(s,2)-3*n3
        n1=10*s-2*n2-3*n3
        if n1<0 or (s<3 and n3) or (s<2 and n2):continue
        gap=0
        for r,n in enumerate((n1,n2,n3),1):
            low=r-2 if not own or r<s else max(-7,5-s)
            gap+=n*(3-r)*low
        lower.append(F(W+gap,3))
    assert lower
    return min(lower),F(W*W,s*(s+9))
P=list(parts(19));assert len(P)==490
lowest=None
for a in P:
    L=[]
    for i,m in enumerate(a):
        groups=[low_bounds(s,i==j)for j,s in enumerate(a)]
        known=171+m+sum(x for x,y in groups)
        squared=1539+19*m+sum(y for x,y in groups)+max(0,known)
        L.append(squared)
    worst=max(L)
    lowest=worst if lowest is None else min(lowest,worst)
    assert worst>3360
assert lowest==F(71744,21)
print("K19 partitions:",len(P),"minimum certified squared sum:",lowest,"frame budget:",3360)
for d,q in ((16,2),(16,4),(17,1),(18,2),(18,4)):
    k=30-d-q
    R=444-14*k-2*(comb(d-1,2)+comb(q-1,2))
    cap=(q+1)*k
    assert R>cap
    print("host",d,"port",q,"one-low triangle lower bound",R,"upper bound",cap)
assert (80+18)//19==80//14==5
assert 5*15<80
print("Five hosts of degree at most 15 cannot supply 80 highs.")
