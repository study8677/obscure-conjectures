from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from next1960_projection import group_cap,one_base,aggregate
def fuse(A,B):
    ans={}
    for (r,x),(s,y) in product(A,B):
        if x+y<=3:ans[r+s]=min(ans.get(r+s,F(3)),x+y)
    return sorted(ans.items())

@lru_cache(None)
def parts(t):
    if not t:return ((),)
    return tuple((k,)+p for k in range(2,t+1) for p in parts(t-k) if not p or k<=p[0])

@lru_cache(None)
def table(D,t):
    if t in (2,4):return group_cap(D,t)
    if D==8 and t==3:return sorted(one_base(8,3,[(0,1,4),(0,2,4),(1,2,4)]).items())
    assert D==12 and t in (3,5,6)
    d=7*t
    return [(0,F(0)),(2,F(d-1,d)),(4,F(2*d-4,d)),(6,F(3*d-9,d)),
            (12,F(d-1,d)),(14,F(2)),(16,F(3*d-1,d)),(22,F(3*d-9,d))]
@lru_cache(None)
def coeff(D,P):
    V=[(0,F(0))]
    for t in P:V=fuse(V,table(D,t))
    return V
def clique(n):return [(r,F(r*(n+1-r),n+1))for r in range(n+1)if r*(n+1-r)<=3*(n+1)]
e10=[(0,F(0)),(5,F(3,2)),(10,F(1))]
q10=[(0,F(0)),(4,F(1)),(6,F(5,4)),(10,F(5,4))]
q9=[(r,F(x))for r,x in [(0,0),(3,1),(5,1),(6,'3/2'),(7,'3/2'),(9,'3/2'),(12,'3/2')]]
q12=[(r,F(x))for r,x in [(0,0),(2,'7/8'),(4,1),(6,'7/8'),(8,'3/2'),(10,'15/8'),(12,'3/2')]]
pats={
 0:(1,4,0,0,0,0,0,1,4,2),9:(0,5,1,0,1,0,0,1,0,3),
 20:(0,5,2,0,0,2,0,0,0,2),
}
def systems(q,H):
    assert 0<=H<=21
    u,w,a,x,y,z,v,s,j,e=pats[q]
    configs=[(x,y,z,v)]
    for (x,y,z,v),W,J in product(configs,parts(w),parts(j)):
        norm=[];diag=[];sizes=[];V=[];opts=[]
        def add(n,l,O,d=None,v=None):
            if not n:return
            sizes.append(n);norm.append(n*l);diag.append(n*l*l if d is None else d)
            V.append(n*(28-l) if v is None else v);opts.append(O)
        add(13*u,14,aggregate(u,clique(13)))
        add(12*w,14,coeff(12,W))
        add(11*a,12,aggregate(a,clique(11)))
        add(7*x,8,aggregate(x,clique(7)))
        add(12*y,0,aggregate(y,q9),d=876*y,v=234*y)
        if y:norm[-1]=102*y
        add(10*z,8,aggregate(z,q10))
        add(12*v,8,aggregate(v,q12))
        add(9*s,10,aggregate(s,clique(9)))
        add(8*j,10,coeff(8,J))
        add(10*e,10,aggregate(e,e10))
        assert sum(sizes)==122 and sum(V)==1952,(q,sizes,V)
        P=[(h,*R) for U in product(*opts)
           if (h:=sum(r for r,_ in U))<=H and h%2 and sum(n for _,n in U)<=3
           for R in [tuple(r for r,_ in U)]]
        yield P,sizes,norm,diag,V
