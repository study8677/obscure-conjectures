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
    ranges=[range(1+isqrt(17*scale//2//H[i][i])) for i in range(r)]
    for k in product(*ranges):
        z=matvec(H,k)
        norm=F(dot(k,z),scale)
        if not 0<norm<=F(17,2):continue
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




n=210;lo=26;hi=28;a,b,c=4,21,30
j=F(b*c,n)
B=lambda d:d*d+d-(b+c)*d+b*c-j
assert (B(lo),B(hi),j)==(3,11,3)
he=int(B(hi)+2*hi-b-c+j);hn=int(B(hi)+j)
moff=lo+hi-b-c+j
me=int(moff)+isqrt(int(B(lo)*B(hi)))
assert (he,hn,me)==(19,14,11)
loss=B(hi)+moff-me
mx=int(a*B(hi)//loss)
assert mx==7
W=(a+b+c)*(hi*hi+hi)-(a*b+a*c+b*c)*hi+a*b*c-F(a*b*c,n)
S=hi**3+3*hi*hi-W
assert S==488
kept=[]
for k in range(8):
 m=hi-k; T=(S-2*k)//2; e=T-me*k
 exc=m*m//4+2*m
 weights=[(a0,m+2-a0) for a0 in range(1,(m+2)//2+1) if m+2-a0<=he+2]
 deficit=min((a0-1)*max(0,he-k-(a0-1)) for a0,b0 in weights)
 assert deficit>a*B(hi)-loss*k and m>hn
 if exc>=e:kept.append(k)
 print(k,m,e,exc,deficit,"ordinary impossible")
assert kept==[0,1,2]
assert 2*(hi-max(kept))-he==33

A,sc,H,R=root_data(8)
q=(0,0,0,0,0,0,1,0)
z=matvec(H,q)
assert all(x%sc==0 for x in z)
t=tuple(x//sc for x in z)
assert t in R
T={v for v in R if dot(v,q)==1}
assert len(T)==56
for v in T:
 w=tuple(x-y for x,y in zip(t,v))
 assert w in T and w!=v and dot(v,matvec(A,w))==-1
print("Unique aggregate: s=28t, a root t. At most 28 of 56 paired eligible roots can be chosen, not 56.")
