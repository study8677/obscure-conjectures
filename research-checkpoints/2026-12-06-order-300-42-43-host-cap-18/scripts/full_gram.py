import sys
from itertools import combinations,combinations_with_replacement
from collections import Counter
from functools import cache
from math import lcm
from fractions import Fraction as Fr

def psd(M):
    a=[row[:] for row in M];n=len(a);prev=1
    for k in range(n):
        d=a[k][k]
        if d<0:return False
        if d==0:
            if any(a[k][j]for j in range(k+1,n)):return False
            continue
        for j in range(k+1,n):
            for i in range(j,n):
                q,r=divmod(a[i][j]*d-a[k][i]*a[k][j],prev)
                assert r==0
                a[i][j]=a[j][i]=q
        prev=d
    return True

def residual(F0,N,A):
 f=len(F0);m=len(N)
 R=[[41 if i==j else 1 if F0[i]>>j&1 else -19 for j in range(f)]for i in range(f)]
 if not psd(R):return False
 X=[]
 def rec(M,k):
    if k==m:return True
    for g in range(max(X,default=-1)+2):
        if any(v==g and not (A[k]>>j&1) for j,v in enumerate(X)):continue
        w=[2 if N[k]>>j&1 else -18 for j in range(f)]
        w += [4 if A[k]>>j&1 and v!=g else -16 for j,v in enumerate(X)]
        mat=[a+[x] for a,x in zip(M,w)]+[w+[24]]
        if psd(mat):
            X.append(g)
            yes=rec(mat,k+1)
            X.pop()
            if yes:return True
    return False
 return rec(R,0)

def projector(F):
    f=len(F)
    G=[[Fr(41 if i==j else 1 if F[i]>>j&1 else -19)for j in range(f)]for i in range(f)]
    for k in range(f):
        d=G[k][k]
        if d<0 or (not d and any(G[j][k]for j in range(k+1,f))):return None
        if d:
            for j in range(k+1,f):
                for i in range(j,f):G[i][j]-=G[i][k]*G[j][k]/d;G[j][i]=G[i][j]
    def coords(mask):
        v=[Fr(2 if mask>>i&1 else -18)for i in range(f)]
        a=Fr(0)
        for k in range(f):
            d=G[k][k]
            if not d:
                if v[k]:return None
            else:
                a+=v[k]*v[k]/d
                for j in range(k+1,f):v[j]-=G[j][k]*v[k]/d
        if a>24:return None
        return tuple(v),24-a
    @cache
    def project(u,v):
        return sum(u[k]*v[k]/G[k][k]for k in range(f)if G[k][k])
    return coords,project

@cache
def pr0(F):return projector(F)
@cache
def Q0(F,N):
    pr=pr0(F)
    if pr is None:return None
    coord,project=pr
    C=[coord(v)for v in N]
    if any(q is None for q in C):return None
    A=[[project(a[0],b[0])for b in C]for a in C]
    return A,[24-A[i][i]for i in range(len(N))]
stats=Counter()
for line in sys.stdin:
    if not line.startswith('GRAPH'):
        print(line.strip());continue
    _,*d=line.split()
    a,f,m,*l=map(int,d)
    F=tuple(l[:f]);N=tuple(l[f:f+m]);B=l[f+m:]
    z=Q0(F,N);stats['input']+=1
    if z is None:continue
    stats['single']+=1
    A,D=z
    if any((-16-A[i][j])**2>D[i]*D[j] and (not(B[i]>>j&1) or (4-A[i][j])**2>D[i]*D[j])
           for i in range(m)for j in range(i)):continue
    stats['pairs']+=1
    if residual(F,N,B):
        stats['psd']+=1
        print('OPEN',F,N,B)
assert not stats['psd']
print('FULL_GRAM',stats['input'],stats['single'],stats['pairs'])
