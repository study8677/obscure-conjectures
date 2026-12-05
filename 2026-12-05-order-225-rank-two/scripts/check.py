"""Exact integer-lattice and support checks for the rank-three basis census."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from sys import argv,stdin
from hashlib import sha256

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def egcd(a,b):
    x,y,z,w=1,0,0,1
    while b:
        q,r=divmod(a,b);a,b=b,r;x,y,z,w=z,w,x-q*z,y-q*w
    return (a,x,y) if a>=0 else (-a,-x,-y)

def member(cols,rhs):
    # Unimodular column gcd elimination, last row to first.
    cols=list(map(list,cols)); rhs=list(rhs)
    for i in reversed(range(len(rhs))):
        j=next((j for j,c in enumerate(cols) if c[i]),None)
        if j is None:
            if rhs[i]: return False
            continue
        p=cols.pop(j)
        for j,q in enumerate(cols):
            a,b=p[i],q[i]
            if not b:continue
            g,u,v=egcd(a,b)
            assert u*a+v*b==g and g>0
            p,cols[j]=([u*x+v*y for x,y in zip(p,q)],
                       [(-b//g)*x+(a//g)*y for x,y in zip(p,q)])
        q,r=divmod(rhs[i],p[i])
        if r:return False
        rhs=[x-q*y for x,y in zip(rhs,p)]
    return not any(rhs)

def maximal(allowed,basis):
    p=set(range(len(allowed)))-set(basis)
    for i in basis:p&=allowed[i]
    def rec(r,p,x):
        if not p and not x:
            yield tuple(sorted(r));return
        u=max(p|x,key=lambda j:len(p&allowed[j]))
        for v in sorted(p-allowed[u]):
            yield from rec(r|{v},p&allowed[v],x&allowed[v])
            p.remove(v);x.add(v)
    yield from rec(set(basis),p,set())

from math import isqrt
from collections import Counter
C=[(39,42,2,35,45,173),(40,42,3,35,45,148),(42,43,10,31,45,84)]
n=225
def det(C):
    return C[0][0]*C[1][1]-C[0][1]**2
for lo,hi,a,b,c,H in C:
    z=F(b*c,n);r=z.denominator
    norm=[int(r*(d*d+d-(b+c)*d+b*c-z)) for d in (lo,hi)]
    S=r*(b-a)*(c-a)
    K=int(r*z)
    M=Counter()
    for cut in range(3):
        u,v=int(not cut),int(cut<2)
        p,q=norm[u],norm[v]
        delta=(lo+u)+(lo+v)-(b+c); low=-K-r*max(0,delta)
        for off in range(low,isqrt(p*q-1)+1,r):
            D=p*q-off*off
            if D<=0:continue
            mat=[(p,off),(off,q)]
            M['basis']+=1
            R=[[q,-off],[-off,p]]
            def codes(d):
                ret=[]
                low=-K-r*max(0,lo+d+lo+u-b-c)
                for x in range(low,isqrt(p*norm[d])+1,r):
                    # p*y**2-2*off*x*y+q*x**2=D norm
                    e=(off*x)**2-p*(q*x*x-D*norm[d])
                    if e<0: continue
                    sr=isqrt(e)
                    if sr*sr!=e:continue
                    for wr in {off*x+sr,off*x-sr}:
                        if wr%p:continue
                        y=wr//p
                        if y<(-K-r*max(0,lo+d+lo+v-b-c)) or (y+K)%r:continue
                        w=(x,y)
                        if d==u and w==mat[0] or d==v and w==mat[1]:continue
                        if any(abs(dot(row,w))>D for row in R):continue
                        ret.append(w)
                return sorted(ret)
            C0,C1=codes(0),codes(1)
            W=C0+C1+mat;t=[0]*len(C0)+[1]*len(C1)+[u,v]
            Cs=[[int(d==0),int(d==1),*w,w[0]**2,w[0]*w[1],w[1]**2] for w,d in zip(W,t)]
            rhs=[n-H,H,0,0,S*p,S*off,S*q]
            if not member(Cs,rhs):M['moment']+=1;continue
            def edge(i,j):
                A=F(dot(W[i],[dot(row,W[j]) for row in R]),D*r)
                d,f=lo+t[i],lo+t[j]
                for e in (0,1):
                    w=A+(d+f-b-c)*e+z
                    if w.denominator!=1 or not 0<=w<=min(d,f)-e:continue
                    for B,C in ((b,c),(a,c),(a,b)):
                        Z=F(B*C,n)
                        diag=lambda x:x*x+x-(B+C)*x+B*C-Z
                        if (w-(d+f-B-C)*e-Z)**2>diag(d)*diag(f):break
                    else:return True
                return False
            m=len(W);E=[set() for _ in W]
            for i,j in combinations(range(m),2):
                if edge(i,j):E[i].add(j);E[j].add(i)
            B={m-2,m-1}
            if m-1 not in E[m-2]:M['basis pair']+=1;continue
            for U in maximal(E,B):
                if member([Cs[j] for j in U],rhs):
                    M['survives']+=1
                    print('pass',(lo,hi),mat,[(t[j],W[j]) for j in U],flush=True)
                else:M['clique']+=1
    print((lo,hi),norm,S,M,flush=True)
    assert M["basis"] and not M["survives"]
