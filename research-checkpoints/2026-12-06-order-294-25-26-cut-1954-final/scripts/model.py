from fractions import Fraction as F
from itertools import product
from next1960_projection import group_cap,aggregate

def long_host_cap(t):
    assert t in (3,5)
    d=7*t
    return [(0,F(0)),(2,F(d-1,d)),(4,F(2*d-4,d)),(6,F(3*d-9,d)),
            (12,F(d-1,d)),(14,F(2,1)),(16,F(3*d-1,d))]

layouts=list(product(((2,3),(5,)),((2,2),(4,))))
def fuse(A,B):
    ans={}
    for (r,x),(s,y) in product(A,B):
        if x+y<=3:ans[r+s]=min(ans.get(r+s,F(3)),x+y)
    return sorted(ans.items())
def model(layout):
    W,V=layout
    P=group_cap(12,2)
    d12=fuse(P,long_host_cap(3)) if W==(2,3) else long_host_cap(5)
    P=group_cap(8,2)
    d8=fuse(P,P) if V==(2,2) else group_cap(8,4)
    clique=lambda n:[(r,F(r*(n+1-r),n+1))for r in range(n+1)if r*(n+1-r)<=3*(n+1)]
    k5=[(0,F(0)),(4,F(1)),(6,F(5,4)),(10,F(5,4))]
    prof=[]
    for R in product(clique(9),clique(11),k5,d12,d8):
        h=sum(r for r,e in R)
        if h<=19 and h%2 and sum(e for r,e in R)<=3:
            prof.append((h,*(r for r,e in R)))
    return prof,(9,11,10,60,32)
