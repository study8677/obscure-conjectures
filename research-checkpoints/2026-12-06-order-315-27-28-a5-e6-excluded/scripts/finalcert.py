"""Reconstruct and check integer separators for the surviving E6 rosters."""
from e6_modes import model,dot,N,o
from itertools import combinations
from sys import argv
import json
u=36
gen=argv[1]=='generate'
if gen:
 import numpy as np
 from scipy.optimize import linprog
def constraints(k,C,S,ids,desc):
 A,B,V,M=model(k,C); P=[V[i] for i in ids]; M=[M[i] for i in ids]
 H=[o]+[x for i,x in enumerate(N) if C>>i&1]
 HA=[[int(dot(x,y)==u)for y in H]for x in H]
 q=[3*u-dot(x,x)for x in P];p=[[dot(x,y)for y in P]for x in P]
 ix=list(combinations(range(k),2));loc={v:j for j,v in enumerate(ix)};n=len(ix)
 assert len(ids)==k and sum(sum(m)-1 for m in M)==S
 t=sum(HA[i][j]for i,j in combinations(range(1,len(H)),2))
 e=(472-k)//2-t-S
 A=[[1]*n,[-1]*n];B=[e,-e];up=[]
 for j,(i,l) in enumerate(ix):
  c=sum(a*b for a,b in zip(M[i],M[l]))
  E=int((u-p[i][l])**2<=q[i]*q[l] and c<=12)
  Z=int(p[i][l]**2<=q[i]*q[l] and c<=9)
  x=[0]*n;x[j]=1;up.append(len(A));A.append(x);B.append(E)
  x=[0]*n;x[j]=-1;A.append(x);B.append(Z-1)
 for i in range(k):
  for j in range(len(H)):
   A.append([int((a==i and M[b][j])or(b==i and M[a][j]))for a,b in ix])
   B.append((15 if M[i][j] else 11)-sum(x*y for x,y in zip(M[i],HA[j])))
 for d in desc:
  if d[0]=='p':
   _,v=d;assert len(v)==k and all(type(x) is int for x in v)
   A.append([-2*u*v[i]*v[j]for i,j in ix])
   B.append(sum(q[i]*v[i]*v[i]for i in range(k))-sum(2*p[i][j]*v[i]*v[j]for i,j in ix))
  else:
   tag,i,j,e,W=d
   assert tag=='c' and 0<=i<j<k and e in (0,1)
   h=sum(a*b for a,b in zip(M[i],M[j]))
   cap=(12 if e else 9)-h
   assert len(W)==max(0,cap+1) and len(W)==len(set(W)) and all(0<=w<k and w not in (i,j) for w in W)
   L=[0]*n
   for w in W:
    L[loc[tuple(sorted((i,w)))]]=1;L[loc[tuple(sorted((j,w)))]]=1
   if not e:L[loc[i,j]]=-1
   A.append(L);B.append(2*len(W)-1)
 return A,B,up
cs=0
for line in open(argv[2]):
 k,C,S,ids,desc,tail=json.loads(line)
 A,B,up=constraints(k,C,S,ids,desc)
 if gen:
  assert tail==2
  Aa=np.array(A,dtype=np.int64);Ba=np.array(B,dtype=np.int64)
  lp=linprog(Ba,A_ub=-Aa.T,b_ub=np.zeros(len(up)),bounds=(0,1),method='highs')
  assert lp.success and lp.fun<0
  for scale in (10**4,10**6,10**8,10**10):
   y=np.rint(lp.x*scale).astype(np.int64)
   dr=np.minimum(Aa.T@y,0)
   y[up]-=dr
   if int(Ba@y)<0:break
  else:raise AssertionError('no witness')
  y=[int(x)for x in y]
 else:y=tail
 assert len(y)==len(B) and all(type(x) is int and x>=0 for x in y)
 assert dot(y,B)<0 and all(dot(y,col)>=0 for col in zip(*A))
 cs+=1
 if gen:print(json.dumps([k,C,S,ids,desc,y],separators=(',',':')))
 else:print('ROSTER',k,C,S,*ids)
print(f'certified low-graph exclusions: {cs}',file=__import__('sys').stderr)
