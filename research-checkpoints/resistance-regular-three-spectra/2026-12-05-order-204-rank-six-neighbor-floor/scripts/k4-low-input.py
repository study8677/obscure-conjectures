"""Exact finite root-slice and arithmetic checks for the rank-seven exclusion."""
from fractions import Fraction as F
from itertools import product, combinations
from math import comb, isqrt, lcm, ceil
import json
import sys

def inverse(A):
    n=len(A)
    M=[list(map(F,row))+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
    det=F(1)
    for i in range(n):
        j=next(j for j in range(i,n) if M[j][i])
        if j!=i:M[i],M[j]=M[j],M[i];det=-det
        p=M[i][i];det*=p
        M[i]=[v/p for v in M[i]]
        for k in range(n):
            if k!=i and M[k][i]:
                c=M[k][i]
                M[k]=[x-c*y for x,y in zip(M[k],M[i])]
    return det,[row[n:] for row in M]

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def matvec(A,b):
    return tuple(dot(v,b) for v in A)

def root_data(r):
    A=[[2*int(i==j) for j in range(r)] for i in range(r)]
    for i,j in [(k,k+1) for k in range(r-2)]+[(2,r-1)]:
        A[i][j]=A[j][i]=-1
    det,Inv=inverse(A)
    assert det=={6:3,7:2,8:1}[r]
    scale=lcm(*(x.denominator for row in Inv for x in row))
    H=[[int(x*scale) for x in row] for row in Inv]
    assert all(x>0 for row in H for x in row)
    R={tuple(int(i==j) for j in range(r)) for i in range(r)}
    pending=list(R)
    while pending:
        alpha=pending.pop()
        for i,a in enumerate(matvec(A,alpha)):
            beta=tuple(x-int(i==j)*a for j,x in enumerate(alpha))
            if beta not in R:
                R.add(beta)
                pending.append(beta)
    assert len(R)=={6:72,7:126,8:240}[r]
    assert all(dot(x,matvec(A,x))==2 for x in R)
    return A,scale,H,sorted(R)

def records(r):
    A,scale,H,R=root_data(r)
    ranges=[range(1+isqrt(12*scale//H[i][i])) for i in range(r)]
    for k in product(*ranges):
        z=matvec(H,k)
        norm=F(dot(k,z),scale)
        if not 0<norm<=12:continue
        slice_=[a for a in R if dot(a,k)==1]
        max_degree=max((sum(dot(a,matvec(A,b))==1 for b in slice_) for a in slice_),default=0)
        cap=len(slice_)
        if r==8 and norm==2:
            assert all(v%scale==0 for v in z)
            t=tuple(v//scale for v in z)
            root_set=set(slice_)
            for a in slice_:
                b=tuple(y-x for x,y in zip(a,t))
                assert b!=a and b in root_set and dot(a,matvec(A,b))==-1
            assert cap%2==0
            cap//=2
        yield {'type':f'E{r}','dominant_inner_products':k,
               'norm_squared':str(norm),'slice_size':len(slice_),
               'largest_slice_degree':max_degree,'component_size_bound':cap}



def low_dual(A,scale,H):
    r=len(A)
    ranges=[range(1+isqrt(3*scale//H[i][i])) for i in range(r)]
    starts=[k for k in product(*ranges) if F(dot(k,matvec(H,k)),scale)<=3]
    seen=set(starts);pending=list(starts)
    while pending:
        k=pending.pop()
        for j in range(r):
            b=tuple(x-k[j]*A[i][j] for i,x in enumerate(k))
            if b not in seen:
                seen.add(b);pending.append(b)
    data={}
    for k in seen:
        x=matvec(H,k);norm=F(dot(k,x),scale)
        assert norm<=3
        data[k]=(x,norm)
    return data


r=8
A,sc,H,R=root_data(r)
ii={a:matvec(A,a) for a in R}
w=next(x for x in records(r) if x['norm_squared']=='2')
k=w['dominant_inner_products'];sl={a for a in R if dot(a,k)==1}
a=min(sl);orbit={a};pending=[a]
while pending:
    f=pending.pop()
    for i in range(r):
        if k[i]:continue
        b=tuple(v-int(i==j)*ii[f][i] for j,v in enumerate(f))
        if b not in orbit:orbit.add(b);pending.append(b)
assert orbit==sl
N=sorted(b for b in sl if dot(a,ii[b])==1)
assert len(N)==27
adj=[sum(1<<j for j,y in enumerate(N) if dot(x,ii[y])==1) for x in N]
bad=[sum(1<<j for j,y in enumerate(N) if dot(x,ii[y])<0) for x in N]
ls=[]
for v,(x,norm) in sorted(low_dual(A,sc,H).items()):
    if dot(v,a)!=1:continue
    assert norm==2
    pr=[dot(v,b) for b in N]
    allow=sum(1<<j for j,c in enumerate(pr) if c in (0,1))
    if allow.bit_count()<18:continue
    one=sum(1<<j for j,c in enumerate(pr) if c==1)
    ls.append((v,x,allow,one))
print(len(N),len(ls))
print(*adj);print(*bad)
for v,x,A0,X in ls:print(A0,X)
for v,_,_,_ in ls:
    row=[F(dot(v,y),sc) for _,y,_,_ in ls]
    assert all(x.denominator==1 for x in row)
    print(*[int(x) for x in row])
