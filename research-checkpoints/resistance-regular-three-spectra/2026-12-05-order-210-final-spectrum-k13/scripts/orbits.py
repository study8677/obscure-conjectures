from collections import defaultdict
from itertools import product,combinations
import sys
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def neg(a):return tuple(-x for x in a)
R=set()
for i,j in combinations(range(8),2):
 for a,b in product((-2,2),repeat=2):
  r=[0]*8;r[i]=a;r[j]=b;R.add(tuple(r))
R.update(r for r in product((-1,1),repeat=8) if r.count(-1)%2==0)
u=(2,2,0,0,0,0,0,0);w=tuple(4**i for i in range(8))
P={v for v in R if dot(v,u)==0 and dot(v,w)>0}
A=sorted(v for v in P if not any(sub(v,q) in P for q in P))
assert len(A)==7
lines=open('order210-final-k13-e8-direction.in').read().splitlines()
W=[tuple(map(int,s.split())) for s in lines[:28]]
Z=[tuple(map(int,s.split())) for s in lines[29:]]
D={v:i for i,v in enumerate(v for w in W for v in (w,neg(w)))}
X=list(D)
def perm(a):
 ret=[]
 for x in X:
  t=dot(a,x);assert t%4==0
  y=tuple(v-t//4*b for v,b in zip(x,a))
  ret.append(1<<D[y])
 return ret
P=[perm(a) for a in A]
C=defaultdict(set)
for line in open('order210-final-k13-e8-masks.out'):
 j,mask=map(int,line.split());C[j].add(mask)
def move(x,p):
 y=0
 while x:
  v=x&-x;x^=v;y|=p[v.bit_length()-1]
 return y
for j,z in enumerate(Z):
 raw=C[j];raw_n=len(raw);gen=[p for a,p in zip(A,P) if dot(a,z)==0]
 seen=set();count=0
 for mask in sorted(raw):
  if mask in seen:continue
  count+=1
  print(j,mask)
  seen.add(mask);q=[mask]
  for x in q:
   for g in gen:
    y=move(x,g)
    if y not in seen:
     assert y in raw
     seen.add(y);q.append(y)
 assert seen==raw
 print(j,raw_n,count,file=sys.stderr)
