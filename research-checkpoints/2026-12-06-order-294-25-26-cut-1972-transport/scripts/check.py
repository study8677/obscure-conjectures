from itertools import combinations_with_replacement
from math import comb
import cut_lattice_edges_filter as base

def check(a,b,sparse):
 C=base.C
 E=sum(m*(k-16)*(k-18)for k,m in a)+sum(m*(h-11)*(h-13)for h,m in b)
 M=58*C-59732+E
 T=52*M-735*C+6*122*172
 Z=376156-189*C-7*E
 e4=T-54*M+729*C
 assert e4%4==0
 G=[(1,k,n,(k-16)//2)for k,n in a]+[(0,k,n,(11-k)//2)for k,n in b]
 p=len(G);P=list(combinations_with_replacement(range(p),2))
 eq=2*p+1; J=len(P)
 U=dict(sparse)
 assert len(U)==len(sparse) and all(type(j)is int and type(v)is int and j>=0 and(j<eq or v>=0)for j,v in sparse)
 rhs=0;D=[[U.pop(2*i,0),U.pop(2*i+1,0)]for i in range(p)]
 for i,(H,k,n,z)in enumerate(G):
  low=k if H else 25-k
  high=26-k if H else k
  rhs+=n*(D[i][0]*low+D[i][1]*high)
 W=U.pop(2*p,0)
 edge2=sum(n*(25+H)*z*z for H,k,n,z in G)-e4//4
 assert edge2%2==0
 rhs+=W*(edge2//2)
 Cap=[U.pop(eq+j,0)for j in range(J)]
 for y,(i,j)in zip(Cap,P):
  if not y:continue
  n,m=G[i][2],G[j][2]
  rhs+=y*(comb(n,2)if i==j else n*m)
 L=[0]*p;S=[0]*p;row=eq+J
 for i,(m,lo,hi) in enumerate(base.make_intervals(a,b,True)+base.make_intervals(b,a,False)):
  H,k,n,z=G[i]
  assert m==n
  bias=m*(49-5*k if H else -35+6*k)
  for l in range(lo//m,hi//m+1):
   v=U.pop(row,0);row+=1
   if not v:continue
   d=(14*l+22)**2-(14*l+8)**2
   L[i]+=v*d;S[i]-=2*v
   rhs+=v*(-2*m*(14*l+8)**2-(bias-m-2*m*l)*d)
 Y=U.pop(row,0);rhs+=Y*882*Z
 assert not U and rhs<0 and all(s+Y>=0 for s in S)
 for y,(i,j) in zip(Cap,P):
  H,k,n,z=G[i];K,h,m,w=G[j]
  v=D[i][K]+D[j][H]+W*z*w+y+L[i]*h*(1-2*K)+L[j]*k*(1-2*H)
  assert v>=0,(i,j,v)
 return rhs
import json,sys
from pathlib import Path
from packing_varint import read_rows
from cut1972_struct_fast import excluded as first
from cut1972_cap17extra import excluded as extra

ledger={}
parts=sorted(Path(sys.argv[3]).glob('dual-*.xzpart'))
last=-1
for i,y in read_rows(b''.join(p.read_bytes()for p in parts)):
 assert i>last
 last=i;ledger[i]=y
n=D=0
R=[]
T=str.maketrans('()','[]')
with open(sys.argv[2]) as f:
 for i,s in enumerate(f):
  n+=1
  a,b,*_=json.loads(s.translate(T))
  if first(a,b) or extra(a,b):
   assert i not in ledger
   D+=1
  elif i in ledger:
   check(a,b,ledger.pop(i))
  else:
   R.append((i,tuple(map(tuple,a)),tuple(map(tuple,b))))
assert not ledger and n==1192905 and D==1089754
print(f'{n} after moment arithmetic; {D} structural exclusions; {n-D-len(R)} exact duals; {len(R)} remaining')
for row in R:print(row)
