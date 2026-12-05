from itertools import combinations,product
from math import gcd
import sys,json
ledger=open(sys.argv[1], "w") if len(sys.argv)>1 else None
from collections import Counter
r=4;nlo=16;nhi=110;S=594
dirs=[tuple(int(i==j) for j in range(r)) for i in range(r)]
for i,j in combinations(range(r),2):
 for sign in (-1,1):
  dirs.append(tuple((1 if k==i else sign if k==j else 0) for k in range(r)))
counts=Counter()
for i,raw in enumerate(sys.stdin):
 w=list(map(int,raw.split()));G=[w[j*r:(j+1)*r] for j in range(r)]
 D,cut,nl,nh=w[16:20]; assert cut==0 and len(w)==20+4*(nl+nh)
 V=[w[j:j+4] for j in range(20,len(w),4)]
 for z in dirs:
  def val(v):
   return sum(a*b for a,b in zip(z,v))**2
  total=S*sum(z[j]*G[j][k]*z[k] for j,k in product(range(4),repeat=2))
  total-=sum(val(v) for v in G)
  grids=[sorted({val(v) for v in V[:nl]}),sorted({val(v) for v in G+V[nl:]})]
  m=total-nlo*grids[0][0]-(nhi-r)*grids[1][0]
  cap=nlo*(grids[0][-1]-grids[0][0])+(nhi-r)*(grids[1][-1]-grids[1][0])
  q=gcd(*(x-g[0] for g in grids for x in g))
  if not 0<=m<=cap or q and m%q:
   counts['MOMENT']+=1
   if ledger:print(json.dumps([i,z,m,cap,q]),file=ledger)
   break
 else:
  counts['KEPT']+=1;print(i,raw.rstrip(),flush=True)
print(counts,file=sys.stderr)
