from itertools import product
from model import systems
N=294
hvals=list(range(1,22,2))

def matrices(data):
    P,S,T,D,V=data
    A=[[r[i+1]for r in P]for i in range(len(V))]+[[int(r[0]==h)for r in P]for h in hvals]
    E=len(A);b=[]
    for c in product((-1,0,1),repeat=len(V)):
        if not any(c) or next(x for x in c if x)!=1:continue
        norm=sum(t*x*x for t,x in zip(T,c))
        diag=sum(d*x*x for d,x in zip(D,c))
        dn=sum(s*x for s,x in zip(S,c))
        y=[N*sum(x*t for x,t in zip(c,r[1:]))**2 for r in P]
        A.extend((y,[-v for v in y]))
        b.extend((N*(25*norm-diag)+84*dn*dn,N*(diag-7*norm)-588*dn*dn))
    return A,E,V,b
def models(q):
    U=[]
    for X in systems(q,21):
        P=X[0]; A,E,V,b=matrices(X)
        if any((P,V,b)==(p,v,a) for p,_,_,v,a in U):continue
        U.append((P,A,E,V,b))
    return U
def rhs(low,V,bs):return V+[low.get(h,0)for h in hvals]+bs
def verify(Y,B,A,E,P):
    assert len(dict(Y))==len(Y)
    assert all(type(i)is int and type(y)is int and 0<=i<len(A) and (i<E or y>=0)for i,y in Y)
    return sum(B[i]*y for i,y in Y)<0 and all(sum(A[i][k]*y for i,y in Y)>=0 for k in range(len(P)))
