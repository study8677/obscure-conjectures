from itertools import product
from fractions import Fraction as F
from next1956_projection import layouts,group_cap,one_base,long_host_cap
hs=(7,9,11,13,15,17)
def frame(a):
    s,j,e,W=a
    K=[(r,F(r*(10-r),10))for r in range(10)if r*(10-r)<=30]
    E10=[(0,F(0)),(5,F(3,2)),(10,F(1))]
    T8=group_cap(8,2) if j==2 else sorted(one_base(8,3,[(0,1,4),(0,2,4),(1,2,4)]).items())
    vals=[K]*s+[E10]*e+[group_cap(12,2) if t==2 else long_host_cap(t) for t in W]+[T8]
    sizes=[9]*s+[10]*e+[12*t for t in W]+[8*j]
    es=[10]*(s+e)+[14]*len(W)+[10]
    P=[]
    def rec(i,n,h,x):
        if h>17 or n>3:return
        if i==len(vals):
            if h in hs:P.append((h,*x))
        else:
            for r,q in vals[i]:rec(i+1,n+q,h+r,(*x,r))
    rec(0,F(0),0,())
    k=len(vals)
    B=[m*(28-l)for m,l in zip(sizes,es)]
    A=[[R[i+1]for R in P]for i in range(k)] + [[int(R[0]==h)for R in P]for h in hs]
    eq=len(A);out=[]
    for c in product((-1,0,1),repeat=k):
        nnz=sum(x!=0 for x in c)
        if not nnz or next(x for x in c if x)!=1:continue
        norm=sum(n*l*x*x for n,l,x in zip(sizes,es,c))
        diag=sum(n*l*l*x*x for n,l,x in zip(sizes,es,c))
        dn=sum(n*x for n,x in zip(sizes,c))
        J=[294*sum(x*r for x,r in zip(c,Q[1:]))**2 for Q in P]
        out.extend(((nnz,J,294*(25*norm-diag)+84*dn*dn),(nnz,[-x for x in J],294*(diag-7*norm)-588*dn*dn)))
    return A,B,eq,out,P

