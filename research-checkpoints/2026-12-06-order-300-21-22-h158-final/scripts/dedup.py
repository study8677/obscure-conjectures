"""Exact graph-isomorphism reduction of integer root rosters."""
from collections import Counter,defaultdict
from centers import roots
def dot(x,y):return sum(a*b for a,b in zip(x,y))
import sys
def adj(g):
 return [frozenset(j for j,v in enumerate(g)if dot(u,v)==4)for u in g]
def color(A):
 c=[len(r)for r in A]
 while True:
  keys=[(c[i],tuple(sorted(c[j]for j in r)))for i,r in enumerate(A)]
  D={k:i for i,k in enumerate(sorted(set(keys)))}
  d=[D[k]for k in keys]
  if d==c:return tuple(sorted(keys)),d
  c=d
def iso(A,B,c,d):
 n=len(A);R={};L=set(range(n));K=defaultdict(list)
 for i,k in enumerate(d):K[k].append(i)
 def search():
  if not L:return True
  U=[(i,[j for j in K[c[i]] if all((i in A[u])==(j in B[v])for u,v in R.items())])for i in L]
  i,V=min(U,key=lambda z:len(z[1]));L.remove(i)
  for j in V:
   K[c[i]].remove(j);R[i]=j
   if search():return True
   del R[i];K[c[i]].append(j)
  L.add(i);return False
 return search()
def reduce(lines):
 T=defaultdict(list)
 for l in lines:
  if not l.endswith('\n'):continue
  row=list(map(int,l.split()));c,n,*r=row
  assert len(r)==8*n
  g=[r[i:i+8]for i in range(0,len(r),8)]
  A=adj(g);key,h=color(A)
  if any(iso(A,B,h,f)for B,f in T[key]):continue
  T[key].append((A,h));yield c,n,*r
if __name__=='__main__':
 for r in reduce(sys.stdin):print('COMP',*r)
