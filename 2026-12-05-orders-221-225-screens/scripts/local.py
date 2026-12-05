import json
from math import ceil, floor
from fractions import Fraction as F
from itertools import combinations_with_replacement
import sys
def evaluate(row):
 n,lo,hi,lam,m,nh=row
 pop={lo:n-nh,hi:nh}
 # Every degree class has two polynomial-projector diagonals.
 pp=[]
 for i in range(3):
  b,c=[l for j,l in enumerate(lam) if j!=i]; sign=(-1)**i
  z=F(b*c,n)
  B={d:sign*(d*d+d-(b+c)*d+b*c-z) for d in pop}
  assert min(B.values())>=0
  pp.append((b,c,z,B))
 def caps(d,f,adj):
  return [w for w in range(min(d,f)+1-adj) if all((w-(d+f-b-c)*adj-z)**2<=B[d]*B[f] for b,c,z,B in pp)]
 ranges={}
 for d,f in combinations_with_replacement(pop,2):
  for A in (0,1):
   r=caps(d,f,A)
   ranges[d,f,A]=ranges[f,d,A]=(min(r),max(r)) if r else None
 out={}
 a,b,c=lam
 for d,f in ((lo,hi),(hi,lo)):
  cubic=(a+b+c)*(d*d+d)-(a*b+a*c+b*c)*d+a*b*c*(1-F(1,n))
  T0=d**3+3*d*d-cubic
  vals=[]
  for k in range(max(0,d-pop[d]+1),min(d,pop[f])+1):
   T=T0+(f-d)*k
   if T%2 or T<0: continue
   x=d*(d-1)+(f-d)*k-T
   blocks=[(d-k,ranges[d,d,1]),(k,ranges[d,f,1]),(pop[d]-1-(d-k),ranges[d,d,0]),(pop[f]-k,ranges[d,f,0])]
   if any(j and r is None for j,r in blocks):continue
   if all(sum(j*r[0] for j,r in bs if j)<=q<=sum(j*r[1] for j,r in bs if j) for bs,q in ((blocks[:2],T),(blocks[2:],x))):
    vals.append(k)
  out[d]=vals
 def sums(vals,cnt):
  a=1
  for _ in range(cnt):
   old,a=a,0
   for v in vals:a|=old<<v
  return a
 lower=ceil(F(a*nh*(n-nh),n)); upper=floor(F(c*nh*(n-nh),n))
 possible=((sums(out[lo],pop[lo])&sums(out[hi],pop[hi]))>>lower)&((1<<(upper-lower+1))-1)
 vals=[lower+j for j in range(possible.bit_length()) if possible>>j&1]
 return out[lo],out[hi],vals
for ln in open(sys.argv[1]):
 row,status,*_=json.loads(ln)
 if status!='RETAIN':continue
 x,y,z=evaluate(row)
 print(row,x,y,(min(z),max(z)) if z else 'EXCLUDED')
