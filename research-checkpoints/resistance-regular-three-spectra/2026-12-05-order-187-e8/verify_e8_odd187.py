"""Independent exact replay of odd high-component sizes 23 and 25."""
from itertools import combinations
from e8_center_187 import ip,vecs
V=list(combinations(range(8),2));N=len(V)
T=[sum(1<<j for j,y in enumerate(V) if x!=y and set(x)&set(y)) for x in V]
P=[tuple(2*int(i in t) for i in range(8)) for t in V]
Q=[tuple(1-a for a in v) for v in P]
def pattern(v,U):
 a=[ip(v,x) for x in U]
 return sum(1<<i for i,k in enumerate(a) if k==4),sum(1<<i for i,k in enumerate(a) if k not in (0,4))
A=[(pattern(v,P),pattern(v,Q),2 if sum(v)==4 else 1) for v in vecs()]
for m,k,exp in [(23,5,(98280,0,0)),(25,3,(3276,2016,0))]:
 row=degree=capacity=0
 for drop in combinations(range(N),k):
  take=((1<<N)-1)^sum(1<<j for j in drop)
  odd=sum(1<<i for i in range(N) if take>>i&1 and (T[i]&take).bit_count()%2)
  E=take^odd
  target=[15-((T[i]^(E if odd>>i&1 else odd))&take).bit_count() if take>>i&1 else 0 for i in range(N)]
  row+=1
  if any(x not in (0,1,3,5) or (x==0 and take>>i&1) for i,x in enumerate(target)):continue
  degree+=1
  upper=[0]*N
  for (a,b),(p,q),mult in A:
   if b&E or q&odd:continue
   bits=(a&E)|(p&odd)
   if bits.bit_count()>14:continue
   for i in range(N):
    if bits>>i&1:upper[i]+=mult
  if all(a>=b for a,b in zip(upper,target)):capacity+=1
 assert (row,degree,capacity)==exp
 print(m,row,degree,capacity)
