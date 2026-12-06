from rank_two import *
from row_moments import admissible_high
from math import gcd
from functools import reduce

def build(t,mode,z):
    P,S,E,e,lo,up,_=mode
    n,l,h,a,b,c,r,s,q,H=t
    ds=(l,h);V=b*c
    N=[n*(d*d+(1-b-c)*d+V)-V for d in ds]
    I,J=(0,1) if N[0] else (1,1)
    A,B=N[I],N[J];det=A*B-P*P
    AA=[(I,A,P),(J,P,B)]
    m=len(S);num=m*4
    def sparse(values):
        out=[0]*num
        for k,v in values:out[k]+=v
        return out
    def bits(i,j,p):
        d,f=ds[i],ds[j];code=(p+V)//n
        return tuple(k for k in (0,1) if max(0,d+f-2*k-n+2)<=code-(b+c-d-f)*k<=min(d,f)-k)
    if z not in bits(I,J,P):return
    E=[row+[0]*(3*m) for row in E];e=e[:]
    G=[];g=[]
    extra=[S.index(A) for A in AA]
    for j,(i,x,y) in enumerate(S):
        rem=int(j in extra)
        for k,(I_,u,v) in enumerate(AA):
            dot=x if k==0 else y
            yy=(1+k)*m+j
            allowed=bits(I_,i,dot)
            G.append(sparse([(yy,1),(j,-1)]));g.append(-rem)
            if 0 not in allowed:G.append(sparse([(yy,-1),(j,1)]));g.append(rem)
            if 1 not in allowed:E.append(sparse([(yy,1)]));e.append(0)
        z0=m*3+j;v0=m+j;u0=2*m+j
        G.append(sparse([(z0,1),(v0,-1)]));g.append(0)
        G.append(sparse([(z0,1),(u0,-1)]));g.append(0)
        G.append(sparse([(z0,-1),(v0,1),(u0,1),(j,-1)]));g.append(-rem)
    for k,(i,x,y) in enumerate(AA):
        d=ds[i];_,xx,yy=AA[1-k]
        e1=d-z;e2=(d-a)*x-z*xx;e3=(d-a)*y-z*yy
        for j,bound in enumerate((e1,e2,e3)):
            E.append(sparse([((1+k)*m+i1,1 if j==0 else x1[j]) for i1,x1 in enumerate(S)]));e.append(bound)
        poss=list(admissible_high(t,i))
        for direction,bound in ((1,max(poss)-z*AA[1-k][0]),(-1,-min(poss)+z*AA[1-k][0])):
            G.append(sparse([((1+k)*m+j,direction*s[0]) for j,s in enumerate(S)]));g.append(bound)
    E.append(sparse([(3*m+j,1) for j in range(m)]));e.append((P+V)//n-(b+c-ds[I]-ds[J])*z)
    for X,x in ((E,e),(G,g)):
        for i,row in enumerate(X):
            d=reduce(gcd,row,abs(x[i]))
            if d>1:X[i]=[v//d for v in row];x[i]//=d
    return E,e,G,g,lo+[0]*(3*m),up+[max(0,u-lo0) for _ in range(3) for u,lo0 in zip(up,lo)]

def optimum(a,u,v):
    E,e,G,g,L,H=a
    s=0
    for j,(l,r) in enumerate(zip(L,H)):
        q=sum(x*y[j] for x,y in zip(u,E))+sum(x*y[j] for x,y in zip(v,G))
        s+=q*(l if q>=0 else r)
    return s-sum(x*y for x,y in zip(u,e))-sum(x*y for x,y in zip(v,g))

