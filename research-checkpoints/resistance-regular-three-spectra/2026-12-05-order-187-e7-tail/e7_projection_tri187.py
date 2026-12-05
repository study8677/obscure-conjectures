"""Exact necessary E7 projection populations for the surviving large shapes."""
from itertools import product,combinations
from collections import defaultdict
from math import lcm
from fractions import Fraction as Q
from collections import Counter
from e67_centers_187 import gram,roots
from certify_frames import find,verify
from sympy import ilcm
import json,sys
G=gram((2,3,1));A=G.inv();D=int(ilcm(*[r.q for r in A]))
B=[[int(D*x) for x in A.row(i)] for i in range(7)]
R=[r for r in roots(G) if r[5]==1]
proj=[]
for q in product(range(-2,3),repeat=7):
 z=[sum(a*b for a,b in zip(row,q)) for row in B]
 f=sum(a*b for a,b in zip(q,z))
 if f>3*D:continue
 b=[sum(a*b for a,b in zip(q,r)) for r in R]
 dot=tuple(b); j=z[5]
 proj.append((dot,f,j,q))

def system(m,mask,profiles=False):
 T=166-m
 J=[i for i in range(27) if mask>>i&1]
 E=[];U=[];P=[]
 H=[tuple(int(x) for x in G*r) for r in map(__import__('sympy').Matrix,(R[j] for j in J))]
 adj=[[sum(x*y for x,y in zip(R[i],hh))==1 for hh in H] for i in J]
 for d,f,j,q in proj:
  dots=[d[i] for i in J];h=sum(dots)
  if any(x not in (0,1) for x in dots) or h>14:continue
  for k in range(h%2,15-h,2):
   low=14-h-k
   t=38-low//2
   inner=sum(adj[i][u] and dots[i] and dots[u] for i in range(len(J)) for u in range(i))
   if not inner<=t<=inner+k*(k-1)//2+low*(h+k)+low*(low-1)//2:continue
   if (1-Q(j,D)-Q(k,16))**2>Q(m-14,16)*Q(3*D-f,D):continue
   P.append((dots,f,j,q,k))
 if profiles:return P
 def add(rows,v,b):
  d=lcm(Q(b).denominator,*(Q(x).denominator for x in v))
  rows.append(({i:int(x*d) for i,x in enumerate(v) if x},int(b*d)))
 add(E,[1]*len(P),21)
 for h,r in enumerate(J):
  need=15-sum(sum(a*b for a,b in zip(R[r],s))==1 for s in H)
  add(E,[x[0][h] for x in P],need)
  internal=sum(adj[h][i] and adj[h][j] and adj[i][j] for i in range(len(J)) for j in range(i))
  v=[x[0][h]*sum(flag*other for flag,other in zip(adj[h],x[0])) for x in P]
  target=(123-need)//2
  # Number of triangles with two low neighbors is between 0 and binom(need,2).
  add(U,v,target-internal)
  add(U,[-x for x in v],internal+need*(need-1)//2-target)

 add(E,[x[2] for x in P],D*Q(51-2*m,2))
 add(U,[-x[4] for x in P],-T)
 add(U,[x[4] for x in P],(17*T)-Q(2*T*T,19).__ceil__())
 # Matrix bounds on the E7 compression from the 6/15/17 split.
 N=len(P)
 dirs=set()
 for t in product(range(-1,2),repeat=7):
  if 0<sum(x*x for x in t)<=4 and next(x for x in t if x)!=-1:dirs.add(t)
 u=tuple(B[i][5] for i in range(7))
 dirs.add(u)
 def iq(x,y):return sum(a*b for a,b in zip(x,y))
 for a in sorted(dirs):
  n=sum(x*y*int(G[i,j]) for i,x in enumerate(a) for j,y in enumerate(a))
  w=a[5]
  h=sum(iq(a,x)**2 for x in H)
  z=[iq(a,x[3])**2 for x in P]
  lo=6*n+w*w-h
  hi=15*n+Q(2*w*w,11)-h
  if lo:add(U,[-t for t in z],-lo)
  add(U,z,hi)
 add(U,[-Q(x[1],D) for x in P],2*m-Q(87,2))
 add(U,[Q(x[1],D) for x in P],105+Q(3,11)-2*m)
 # All coordinates of the sum of low projections, not just its center pairing.
 for j in range(7):
  add(E,[v[3][j] for v in P],17*(j==5)-sum(v[j] for v in H))
 # Pairings between projected rows constrain the actual low adjacency.
 # If two low projections have dot minus the residual-product bound >0,
 # adjacency is forced. Each selected type has degree 14, hence at most
 # 14 - its two high-neighbor counts such low neighbors.
 types=defaultdict(list)
 for i,(d,f,j,q,k) in enumerate(P):types[q].append(i)
 for q,J in types.items():
  f,j=P[J[0]][1:3]
  if f==3 and j==1:cap=3
  elif f==4:cap=2 if j==D else 1
  else:continue
  v=[0]*N
  for i in J:v[i]=1
  add(U,v,cap)
 Z={q:tuple(sum(a*b for a,b in zip(t,q)) for t in B) for q in types}
 for q,UQ in types.items():
  d,f,j,_,k=P[UQ[0]]
  forced=set()
  for b,UB in types.items():
   fb=P[UB[0]][1]
   val=iq(q,Z[b])
   if val>0 and val*val>(3*D-f)*(3*D-fb):forced.update(UB)
  for i in UQ:
   h=sum(P[i][0])+P[i][4]
   # Conditional inequalities, activated when type (projection, k) is present.
   # Later exact population verifier checks each occupied type.
   if i in forced and len(forced)==1:
    z=[0]*N;z[i]=1;add(U,z,15-h)
 return E,U,len(P)
def run(mode,path):
 rec=iter(map(json.loads,open(path))) if mode=='verify' else None
 for row in open('E7_SHAPES.out'):
  m,a,n=map(int,row.split())
  s=system(m,a)
  if rec is None:
   v=find(s); print(json.dumps([m,a,n,s[2],v],separators=(',',':')),flush=True)
  else:
   mm,aa,nn,c,v=next(rec);assert (mm,aa,nn,c)==(m,a,n,s[2])
   if v is not None:assert verify(s,v)
 if rec is not None:assert next(rec,None) is None
if __name__=='__main__':run(*sys.argv[1:])
