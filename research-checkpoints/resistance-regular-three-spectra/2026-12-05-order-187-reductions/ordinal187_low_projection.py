"""Exact necessary linear conditions on the low-vector types for order 187."""
from certify_frames import det,find,verify
from itertools import combinations,combinations_with_replacement,product
from pathlib import Path
import sys,json

def psd(A):
 n=len(A)
 return all(det([[A[i][j] for j in C] for i in C])>=0
            for k in range(1,n+1) for C in combinations(range(n),k))

def models():
 for k in (1,2,3):
  for counts in combinations_with_replacement(range(1,22),k):
   if sum(counts)!=21:continue
   for dots in product(range(-1,4),repeat=k*(k-1)//2):
    G=[[4 if i==j else 0 for j in range(k)] for i in range(k)]
    for (i,j),d in zip(combinations(range(k),2),dots):G[i][j]=G[j][i]=d
    if psd(G):yield counts,G

def system(counts,G):
 k=len(counts)
 P=[]
 for z in product(range(-1,5),repeat=k):
  if not psd([list(v)+[a] for v,a in zip(G,z)]+[list(z)+[6]]):continue
  for a in product(range(6),repeat=k):
   if sum(a) in (1,3,5) and all(t==0 or s>=0 for t,s in zip(a,z)) and sum(t*(6-s) for t,s in zip(a,z))<=12:
    P.append((z,a))
 pairs=list(combinations_with_replacement(range(k),2))
 idx={p:len(P)+i for i,p in enumerate(pairs)}
 E=[];U=[]
 Q=len(P)+len(pairs)
 def add(rows,v,b):rows.append(({i:int(t) for i,t in v.items() if t},int(b)))
 add(E,{i:1 for i in range(len(P))},166)
 for t in range(k):
  add(E,{i:v[0][t] for i,v in enumerate(P)},-sum(c*G[j][t] for j,c in enumerate(counts)))
  for u in range(t,k):
   add(E,{i:v[0][t]*v[0][u] for i,v in enumerate(P)},135*G[t][u]-sum(c*G[j][t]*G[j][u] for j,c in enumerate(counts)))
 for (i,j),a in idx.items():
  add(U,{a:1},counts[i]*(counts[j]-int(i==j)))
 for i in range(k):
  I=[idx[min(i,j),max(i,j)] for j in range(k)]
  add(E,{**{a:v[1][i] for a,v in enumerate(P)},**dict.fromkeys(I,1)},14*counts[i])
  for t in range(k):
   add(E,{**{a:v[1][i]*v[0][t] for a,v in enumerate(P)},**{a:G[j][t] for j,a in enumerate(I)}},12*G[i][t]*counts[i])
  for j in range(i,k):
   # Count common high neighbors across unordered pairs of low vertices.
   if i==j:
    add(U,{a:v[1][i]*(v[1][i]-1)//2 for a,v in enumerate(P)},5*counts[i]*(counts[i]-1)//2)
   else:
    add(U,{a:v[1][i]*v[1][j] for a,v in enumerate(P)},(G[i][j]+1)*counts[i]*counts[j])
 return E,U,Q

def main(mode,path):
 if mode=='verify':
  records=iter(map(json.loads,Path(path).open()))
  for counts,G in models():
   c,g,v=next(records)
   assert c==list(counts) and g==G
   if v is not None:assert verify(system(counts,G),v)
  assert next(records,None) is None
 else:
  for counts,G in models():
   s=system(counts,G);v=find(s)
   print(json.dumps([counts,G,v],separators=(',',':')),flush=True)
if __name__=='__main__':main(*sys.argv[1:])
