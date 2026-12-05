"""Screen the weighted centers of full E8 high-lattice components.

Coordinates are twice the real E8 lattice coordinates. This only applies
to exceptional root lattices of full type E8, not types E6 or E7.
"""
from collections import Counter
from itertools import combinations,combinations_with_replacement,product,permutations

def vecs():
 for i,j in combinations(range(8),2):
  for a,b in product((-2,2),repeat=2):
   yield tuple(a if k==i else b if k==j else 0 for k in range(8))
 for a in product((-1,1),repeat=8):
  if sum(a)%4==0:yield a

def centers():
 for p in (0,1):
  for v in combinations_with_replacement(range(p,7,2),8):
   norm=sum(x*x for x in v)
   if not 0<norm<=44 or norm%8:continue
   for sig in (1,-1):
    if sig==-1 and not v[0]:continue
    u=(sig*v[0],*v[1:])
    if sum(u)%4==0:yield norm//4,u

def ip(v,w):
 return sum(x*y for x,y in zip(v,w))

def main():
 R=list(vecs());assert len(R)==240
 for n,c in centers():
  sl=[v for v in R if ip(c,v)==4]
  adj=[{j for j,w in enumerate(sl) if ip(v,w)==4} for v in sl]
  P=set(range(len(sl)))
  while True:
   Q={i for i in P if len(adj[i]&P)>=10}
   if P==Q:break
   P=Q
  print(n,','.join(map(str,c)),len(sl),len(P),max((len(adj[i]&P) for i in P),default=0))
if __name__=='__main__':main()
