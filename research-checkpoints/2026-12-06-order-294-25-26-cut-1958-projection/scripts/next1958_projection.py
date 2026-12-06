from fractions import Fraction as F
from itertools import combinations,product
from pathlib import Path
from functools import lru_cache
import ast
from next1960_projection import group_cap,aggregate

def inverse(A):
 n=len(A)
 Z=[[F(x)for x in row]+[F(i==j)for j in range(n)]for i,row in enumerate(A)]
 for k in range(n):
  s=next((i for i in range(k,n)if Z[i][k]),None)
  if s is None:return None
  Z[k],Z[s]=Z[s],Z[k]
  pivot=Z[k][k];Z[k]=[u/pivot for u in Z[k]]
  for i in range(n):
   if i!=k and (v:=Z[i][k]):Z[i]=[a-v*b for a,b in zip(Z[i],Z[k])]
 return [r[n:]for r in Z]

def projection_table(Q):
 I=[]
 for j in range(len(Q)):
  J=I+[j]
  if inverse([[Q[u][v]for v in J]for u in J]) is not None:I=J
 X=inverse([[Q[u][v]for v in I]for u in I])
 Y=[[sum(v*u for v,u in zip([r[j]for j in I],c))for c in zip(*X)] for r in Q]
 answer={}
 for mask in product((0,1),repeat=len(I)):
  a=[sum(x*b for x,b in zip(row,mask))for row in Y]
  if any(x not in (0,1)for x in a):continue
  r=int(sum(a))
  norm=sum(mask[i]*sum(v*b for v,b in zip(X[i],mask))for i in range(len(I)))
  if norm<=3:answer[r]=min(answer.get(r,norm),norm)
 return answer

def ordinary_oct():
 pairs=[(i,j)for i,j in combinations(range(6),2)if i//2!=j//2]
 assert len(pairs)==12
 Q=[[len(set(a)&set(b))for b in pairs]for a in pairs]
 return Q

@lru_cache(None)
def pure12_cap():
 import json
 p=Path(__file__).resolve().parent.parent/'certificates'/'pure12.json'
 A=json.loads(p.read_text())
 assert len(A)==7 and all(len(G)==12 and all(len(row)==12 and sum(row)==6 for row in G)for G in A)
 H=[ordinary_oct()]+[[[2 if i==j else x for j,x in enumerate(row)]for i,row in enumerate(G)]for G in A]
 vals={}
 for Q in H:
  for r,v in projection_table(Q).items():
   if v<=3: vals[r]=min(vals.get(r,F(3)),v)
 return sorted(vals.items())

def long_host_cap(t):
 assert t in (3,5)
 d=7*t
 return [(0,F(0)),(2,F(d-1,d)),(4,F(2*d-4,d)),(6,F(3*d-9,d)),(12,F(d-1,d)),(14,F(2,1)),(16,F(3*d-1,d))]

def model1958(a):
    KG=lambda m:[(r,F(r*(m+1-r),m+1))for r in range(m+1)if F(r*(m+1-r),m+1)<=3]
    E10=[(0,F(0)),(5,F(3,2)),(10,F(1))]
    if a==(5,):W=long_host_cap(5)
    else:
      assert a==(2,3)
      A,B=group_cap(12,2),long_host_cap(3)
      w={}
      for (i,x),(j,y)in product(A,B):
        if x+y<=3:w[i+j]=min(w.get(i+j,F(3)),x+y)
      W=sorted(w.items())
    vals=[KG(11),KG(9),aggregate(3,E10),W,pure12_cap()]
    profiles=[]
    for z in product(*vals):
        h=sum(r for r,e in z)
        if h%2 and h<=21 and sum(e for r,e in z)<=3:
            profiles.append((h,*(r for r,e in z)))
    return sorted(set(profiles))

if __name__=='__main__':
    print('pure12',pure12_cap(),flush=True)
    for a in ((2,3),(5,)):
        print(a,len(model1958(a)),flush=True)
