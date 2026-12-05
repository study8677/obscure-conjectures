from fractions import Fraction as F
from math import lcm,gcd,comb
import sys
cases=[]
for a,b in [(a,14-a) for a in range(1,8)]:
 for A in range((b-1)//2+1):
  if A and (b%2 or b>14 or b<10):continue
  for r in range(min(a-1,b-1-2*A)+1):
   if a<=4 and r:continue
   edges=comb(a-1,2)+comb(b-1,2)-A+r
   if not 25<=edges<=145:continue
   roots=[]
   leaves=list(range(2,2+a-1));offs=2+a-1
   for j in leaves:roots.append({0:1,j:1})
   right=leaves[:r]+list(range(offs,offs+b-1-2*A-r));offs+=b-1-2*A-r
   for j in right:roots.append({1:1,j:1})
   for j in range(offs,offs+A):roots.extend([{1:1,j:1},{1:1,j:-1}])
   assert len(roots)==12
   adj=[sum(1<<j for j,y in enumerate(roots) if sum(v*y.get(i,0) for i,v in x.items())==1) for x in roots]
   assert sum(x.bit_count() for x in adj)//2==edges
   masks=[];points=[]
   for mask in range(1<<12):
    if mask.bit_count()>12:continue
    bits=[(mask>>j)&1 for j in range(12)]
    req=[]
    for j in range(r):req.append(F(1+bits[j]-bits[a-1+j],2))
    for j in range(A):req.append(1-F(bits[a+b-2-2*A+2*j]+bits[a+b-2-2*A+2*j+1],2))
    if req and len(set(req))!=1:continue
    c=[F(0)]*(offs+A);t=[0]*(offs+A)
    c[1]=1;t[0]=1;t[1]=-1
    for j,idx in enumerate(leaves):c[idx]=bits[j];t[idx]=-1
    for j,idx in enumerate(right[r:],r):c[idx]=bits[a-1+j]-1;t[idx]=1
    for j in range(A):c[offs+j]=F(bits[a+b-2-2*A+2*j]-bits[a+b-2-2*A+2*j+1],2)
    p=req[0] if req else -F(sum(x*y for x,y in zip(c,t)),sum(x*x for x in t))
    v=[x+p*y for x,y in zip(c,t)]
    assert all(sum(v[i]*coef for i,coef in root.items())==bit for root,bit in zip(roots,bits))
    if sum(x*x for x in v)<=3:masks.append(mask);points.append(v)
   d=lcm(*(x.denominator for v in points for x in v))
   raw=[[int(x*d) for x in v] for v in points]
   C=[[sum(x*y for x,y in zip(u,v)) for v in raw] for u in raw]
   g=gcd(d*d,*(x for row in C for x in row));sc=d*d//g
   C=[[x//g for x in row] for row in C]
   cases.append((a,b,A,r,adj,masks,sc,C))
print(len(cases))
for a,b,A,r,adj,masks,sc,C in cases:
 print(f'{a}-{b}',f'{A}-{r}',1,12,len(masks),sc,0)
 print(*adj);print(*[0]*12)
 for i,x in enumerate(masks):print((1<<12)-1,x,3*sc-C[i][i])
 for row in C:print(*row)
