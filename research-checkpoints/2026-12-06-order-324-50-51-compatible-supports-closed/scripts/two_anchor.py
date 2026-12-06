from neighborhood import *
from math import gcd
from functools import reduce
def build2(t,mode,sel,z):
    ty,pp,S,E,e,lo,up=mode
    n,l,h,a,b,c,r,s,q,H=t
    ds=(l,h);V=b*c;gcd_=gcd(n,V);p,q,v=pp
    N=[(n*(d*d+(1-b-c)*d+V)-V)//gcd_ for d in ds]
    d0,d1,d2=map(N.__getitem__,ty)
    M=((d0,p,q),(p,d1,v),(q,v,d2))
    i,j=sel;I,J=ty[i],ty[j];P=M[i][j]
    AA=[(ty[j],*M[j]) for j in sel]
    m=len(S);num=m*4
    def sparse(values):
        out=[0]*num
        for k,v in values:out[k]+=v
        return out
    def bits(i,j,p):
        d,f=ds[i],ds[j];code=(p*gcd_+V)//n
        return tuple(k for k in (0,1) if max(0,d+f-2*k-n+2)<=code-(b+c-d-f)*k<=min(d,f)-k)
    if z not in bits(I,J,P):return
    E=[row+[0]*(3*m) for row in E];e=e[:]
    G=[];g=[]
    extra=[S.index(A) for A in AA]
    for j,s in enumerate(S):
        i=s[0];rem=int(j in extra)
        for k,(I_,*v) in enumerate(AA):
            dot=s[sel[k]+1]
            yy=(1+k)*m+j
            allowed=bits(I_,i,dot)
            G.append(sparse([(yy,1),(j,-1)]));g.append(-rem)
            if 0 not in allowed:G.append(sparse([(yy,-1),(j,1)]));g.append(rem)
            if 1 not in allowed:E.append(sparse([(yy,1)]));e.append(0)
        z0=m*3+j;v0=m+j;u0=2*m+j
        G.append(sparse([(z0,1),(v0,-1)]));g.append(0)
        G.append(sparse([(z0,1),(u0,-1)]));g.append(0)
        G.append(sparse([(z0,-1),(v0,1),(u0,1),(j,-1)]));g.append(-rem)
    for k,(i,*x) in enumerate(AA):
        d=ds[i];_,*y=AA[1-k]
        e0=[d-z]+[(d-a)*u-z*v for u,v in zip(x,y)]
        for j,bound in enumerate(e0):
            E.append(sparse([((1+k)*m+i1,1 if j==0 else x1[j]) for i1,x1 in enumerate(S)]));e.append(bound)
        poss=list(admissible_high(t,i))
        for direction,bound in ((1,max(poss)-z*AA[1-k][0]),(-1,-min(poss)+z*AA[1-k][0])):
            G.append(sparse([((1+k)*m+j,direction*s[0]) for j,s in enumerate(S)]));g.append(bound)
    E.append(sparse([(3*m+j,1) for j in range(m)]));e.append((P*gcd_+V)//n-(b+c-ds[I]-ds[J])*z)
    for X,x in ((E,e),(G,g)):
        for i,row in enumerate(X):
            d=reduce(gcd,row,abs(x[i]))
            if d>1:X[i]=[v//d for v in row];x[i]//=d
    C=[up[j]-int(j in extra) for j in range(m)]
    return E,e,G,g,lo+[0]*(3*m),up+C*3
