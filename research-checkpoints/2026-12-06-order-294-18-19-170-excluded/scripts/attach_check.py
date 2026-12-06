from itertools import product,combinations
from fractions import Fraction as F
from pathlib import Path
import json

def dot(a,b):return sum(x*y for x,y in zip(a,b))
C={}
for l in Path('certificates/attach-dual.jsonl').read_text().splitlines():
    k,A,J,p,y=json.loads(l)
    assert (k,A,J,p) not in C and all(type(x) is int for x in y)
    C[k,A,J,p]=y
assert len(C)==13
for k,A,J in ((6,4,11),(6,6,9),(8,4,9)):
 for p in range(1,(J-1)//2+1):
    # Fix high shapes in coordinate order i,j, ordinary big, ordinary small,
    # paired pendant coordinates.
    n=2+(J-1-2*p)+(A-1)+p
    a=[0]*n;a[0]=a[1]=1
    H=[a]
    u=J-1-2*p;v=A-1
    for j in range(u+v+p):
      z=[0]*n;z[int(u<=j<u+v)]=z[2+j]=1;H.append(z)
      if j>=u+v:
       z=z[:];z[2+j]=-1;H.append(z)
    assert len(H)==A+J-1
    adj=[[int(dot(x,y)==1)for y in H]for x in H]
    T=sum(adj[i][j]for i,j in combinations(range(1,len(H)),2))
    Q=[]
    for x,y in ((0,2),(2,0),(1,1)):
      for z in product((0,2),repeat=u+v+p):
       X=[x,y]+[z[i]-(x if i<u or i>=u+v else y) for i in range(len(z))]
       if dot(X,X)>12:continue
       V=[dot(X,w)for w in H]
       if any(t not in (0,2)for t in V):continue
       m=[t//2 for t in V]
       if any(dot(m,row)>(9 if q else 7)for row,q in zip(adj,m)):continue
       Q.append((m,dot(X,X)))
    req=2*(102-k//2-T)-k*9
    if not Q:
      print(k,A,J,p,'empty')
      continue
    rows=[[1]*len(Q),[-(sum(m)-1)for m,n in Q]]
    vals=[k,-req]
    for j in range(1,len(H)):
     rows.append([m[j]for m,n in Q]);vals.append(12-dot(adj[0],adj[j]))
    for i,(m,n) in enumerate(Q):
     if n<=4:continue
     rows.append([int(j==i)for j in range(len(Q))]);vals.append(min(1 if sum(m)>7 else k,8//(n-4)))
    y=C.pop((k,A,J,p))
    assert len(y)==len(rows) and min(y[1:])>=0
    rhs=sum(u*v for u,v in zip(y,vals))
    assert rhs<0
    assert all(sum(u*v for u,v in zip(y,c))>=0 for c in zip(*rows))
    print('Attached-host mode',k,A,J,p,'patterns',len(Q),'exact RHS',rhs)
assert not C
