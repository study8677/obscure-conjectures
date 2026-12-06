from itertools import product
from fractions import Fraction as F
from model import e10,clique,table

layouts=list(product(((2,2),(4,)),repeat=2))
hs=(3,5,7,9,11,13,15,17)
def frame(layout, cap):
    W,J=layout
    vals=[clique(13),clique(9),e10,e10]+[table(12,t)for t in W]+[table(8,t)for t in J]
    sizes=[13,9,10,10]+[12*t for t in W]+[8*t for t in J]
    es=[14,10,10,10]+[14]*len(W)+[10]*len(J)
    P=[]
    def rec(i,n,h,R):
        if h>17 or n>3:return
        if i==len(vals):
            if h in hs:P.append((h,*R))
        else:
            for r,q in vals[i]:
                rec(i+1,n+q,h+r,(*R,r))
    rec(0,F(0),0,())
    k=len(vals)
    B=[m*(28-l) for m,l in zip(sizes,es)]
    assert sum(B)==1952
    A=[[R[i+1]for R in P]for i in range(k)]+[[int(R[0]==h)for R in P]for h in hs]
    eq=len(A);out=[]
    for c in product((-1,0,1),repeat=k):
        nnz=sum(x!=0 for x in c)
        if not nnz or nnz>cap or next(x for x in c if x)!=1:continue
        norm=sum(n*l*x*x for n,l,x in zip(sizes,es,c))
        diag=sum(n*l*l*x*x for n,l,x in zip(sizes,es,c))
        dn=sum(n*x for n,x in zip(sizes,c))
        J=[294*sum(x*r for x,r in zip(c,Q[1:]))**2 for Q in P]
        out.extend(((J,294*(25*norm-diag)+84*dn*dn),([-x for x in J],294*(diag-7*norm)-588*dn*dn)))
    return A,B,eq,out,P
