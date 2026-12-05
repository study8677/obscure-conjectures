from fractions import Fraction as F
from math import isqrt
from itertools import combinations,product
import sys
while h:=sys.stdin.readline():
 r,s,n=map(int,h.split()); H=[list(map(int,sys.stdin.readline().split())) for _ in range(r)];R=[list(map(int,sys.stdin.readline().split())) for _ in range(n)]
 if r!=7:continue
 d=lambda a,b:sum(x*y for x,y in zip(a,b))
 def rootdot(a,b):
  z=2*d(a,b)-sum(a[i]*b[i+1]+b[i]*a[i+1] for i in range(r-2))
  return z-a[2]*b[r-1]-b[2]*a[r-1]
 for k in product(*(range(1+isqrt((2*s-1)//H[i][i])) for i in range(r))):
  x=d(k,[d(k,row) for row in H])
  if not 0<x<2*s:continue
  C=[v for v in R if d(v,k)==1]
  print(k,F(x,s),len(C))
  adj=[sum(1<<i for i,b in enumerate(C) if rootdot(a,b)==1) for a in C]
  print('degrees',sorted(set(a.bit_count() for a in adj)))
  for j in range(5):
   configs=[]
   for D in combinations(range(len(C)),j):
    mask=sum(1<<i for i in D)
    if all((a & mask).bit_count()%2==0 for i,a in enumerate(adj) if not(mask>>i&1)):
      configs.append(D)
   keep=[]
   for D in configs:
    m=((1<<len(C))-1)^sum(1<<i for i in D)
    ok=True
    for v in range(len(C)):
     if not m>>v&1:continue
     hn=m&adj[v];k0=16-hn.bit_count()
     e=sum((adj[u]&hn).bit_count() for u in range(len(C)) if hn>>u&1)//2
     need=73-k0//2-e
     if k0 not in (0,2,4,6) or need<0 or need>7*k0:
      ok=False;break
    if ok:keep.append(D)
   if j != 3:
    print("E7",j,len(configs),len(keep))
    continue
   from collections import Counter
   A=sorted(k0 for k0 in product(*(range(1+isqrt(3*s//H[i][i])) for i in range(r))) if 0<d(k0,[d(k0,row) for row in H])<=3*s)
   dual=set(A);Q=A[:]
   Cmat=[[2*(i==j) for j in range(r)] for i in range(r)]
   for i in range(r-2):Cmat[i][i+1]=Cmat[i+1][i]=-1
   Cmat[2][r-1]=Cmat[r-1][2]=-1
   for w in Q:
    for i in range(r):
     t=tuple(x-w[i]*y for x,y in zip(w,Cmat[i]))
     if t not in dual:dual.add(t);Q.append(t)
   visit=Counter()
   for D in keep:
    mask=((1<<len(C))-1)^sum(1<<i for i in D)
    sR=[sum(v[i] for j,v in enumerate(C) if mask>>j&1) for i in range(r)]
    assert d(sR,k)==24 and sR==[16*F(d(k,row),s) for row in H]
    for v in range(len(C)):
     if mask>>v&1:
      hn=mask&adj[v]
      assert hn.bit_count()==14
      assert sum((adj[u]&hn).bit_count() for u in range(len(C)) if hn>>u&1)==120
    options=set()
    for p in dual:
     vals=[d(p,v) if mask>>i&1 else 0 for i,v in enumerate(C)]
     if min(vals)<0 or max(vals)>1 or sum(vals)!=8:continue
     I=sum(1<<i for i,x in enumerate(vals) if x)
     if any(not 4<=(adj[v]&I).bit_count()<=7 for v in range(len(C)) if I>>v&1):continue
     options.add(I)
    visit['cases']+=1
    visit['options']+=len(options);visit['max_options']=max(visit['max_options'],len(options))
    sol=0
    for X in combinations(sorted(options),6):
     if any((a&b).bit_count()>6 for a,b in combinations(X,2)):continue
     if any(sum(i>>v&1 for i in X)!=2 for v in range(len(C)) if mask>>v&1):continue
     edges={}
     good=True
     for v in range(len(C)):
      if not mask>>v&1:continue
      i,j=[i for i,w in enumerate(X) if w>>v&1]
      a=(adj[v]&X[i]).bit_count();b=(adj[v]&X[j]).bit_count()
      e=12-a-b
      if e not in (0,1) or max(a,b)+e>7 or ((i,j) in edges and edges[i,j]!=e):
       good=False;break
      edges[i,j]=e
     if good:sol+=1
    visit['sol']+=sol
   print('24 vertex:',sorted(visit.items()))
