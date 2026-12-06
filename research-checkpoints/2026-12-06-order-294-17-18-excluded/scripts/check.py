from itertools import product,combinations
from math import isqrt
from common import verify
from pathlib import Path
import gzip
from math import gcd
import json

def d(x,y):return 3*sum(i*j for i,j in zip(x,y))+sum(x)*sum(y)
def cliques(g):
 def R(C,P,X):
  if not P and not X:yield tuple(C);return
  u=max(P|X,key=lambda u:len(P&g[u]))
  for v in sorted(P-g[u]):
   yield from R(C+[v],P&g[v],X&g[v])
   P.remove(v);X.add(v)
 return R([],set(range(len(g))),set())
def inconsistent(A,b):
    R=[list(x)+[y]for x,y in zip(A,b)]
    p=0
    for j in range(len(R[0])-1):
        k=next((i for i in range(p,len(R))if R[i][j]),None)
        if k is None:continue
        R[p],R[k]=R[k],R[p]
        a=R[p][j]
        for i in range(p+1,len(R)):
            b=R[i][j]
            if not b:continue
            L=[x*a-y*b for x,y in zip(R[i],R[p])]
            g=gcd(*L)
            R[i]=[x//g for x in L] if g else L
        p+=1
    return any(not any(q[:-1]) and q[-1] for q in R)
V=[p for p in product(range(-1,5),repeat=3)if d(p,p)<=72]
norms=[72-d(p,p)for p in V]
D=[[d(p,q)for q in V]for p in V]
dot=[[(tuple(v for m in range(-4,5) if (v:=18*m-x)**2<=norms[i]*norms[j]))for j,x in enumerate(row)]for i,row in enumerate(D)]
G=[[5 if i==j else -1 for i in range(3)]for j in range(3)]
ix=[(i,j)for i in range(3)for j in range(i,3)]
target=[124,170,0,0,0,*(260*G[i][j]for i,j in ix),0,0]
T0=[(1,0,*x,*(x[i]*x[j]for i,j in ix),0,0)for x in G]
print('profiles',len(V),flush=True)
ledger={}
for p in sorted(Path('certificates').glob('three-*.jsonl.gz')):
    with gzip.open(p,'rt') as f:
        for l in f:
            i,j,t,I,y=json.loads(l);key=(i,j,t,tuple(I))
            assert key not in ledger and all(type(x) is int for x in y)
            ledger[key]=y
n=cs=remain=certs=0
for i,u in enumerate(V):
 if tuple(sorted(u))!=u or norms[i]==0:continue
 for j,v in enumerate(V):
  A,B=norms[i],norms[j]
  if B==0:continue
  for w in dot[i][j]:
   det=A*B-w*w
   if det<=0:continue
   n+=1
   Q=[(k,x,y)for k in range(len(V))for x in dot[i][k]for y in dot[j][k]if B*x*x+A*y*y-2*w*x*y==norms[k]*det]
   if not (min(x for k,x,y in Q)<=0<=max(x for k,x,y in Q) and min(y for k,x,y in Q)<=0<=max(y for k,x,y in Q)):continue
   g=[set()for _ in Q]
   for p,q in combinations(range(len(Q)),2):
    k,x,y=Q[p];l,z,t=Q[q]
    if (B*x*z+A*y*t-w*(x*t+y*z)+D[k][l]*det)%(18*det)==0:g[p].add(q);g[q].add(p)
   for I in cliques(g):
    if Q.index((i,A,w)) not in I or Q.index((j,w,B)) not in I:continue
    if not (min(Q[p][1]for p in I)<=0<=max(Q[p][1]for p in I) and min(Q[p][2]for p in I)<=0<=max(Q[p][2]for p in I)):continue
    T=T0+[(0,1,*V[k],*(V[k][a]*V[k][b]for a,b in ix),x,y)for k,x,y in (Q[p]for p in I)]
    cs+=1
    M=list(zip(*T))
    if inconsistent(M,target):continue
    verify(M,target,3,ledger.pop((i,j,w,tuple(sorted(I)))))
    certs+=1
assert not ledger and (n,cs,certs)==(14269,20993,7204)
print('anchors',n,'cliques',cs,'duals',certs)
print('The order-294 degree-17/18 row is excluded.')
