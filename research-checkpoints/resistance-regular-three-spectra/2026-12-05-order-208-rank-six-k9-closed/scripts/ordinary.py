from fractions import Fraction as F
from math import comb
K=9;Q=15;T=198
for c in range(127,136):
 a,b=divmod(c,15)
 assert (15-b)*comb(a,2)+b*comb(a+1,2)>36*13
emin=T-(126+K*Q)//2
assert emin==68
found=[]
for a in range(1,17//2+1):
 b=17-a
 base=comb(a-1,2)+comb(b-1,2)
 if base<emin:continue
 found.append((a,b))
 assert a<13
 for A in range((b-1)//2+1):
  if A and (b%2==0 or not 13<=b<=18):continue
  e=base-A
  if e<emin:continue
  need=T-e
  if A==0:
   cand=[r for r in range(1,min(b,Q+1)+1) if r-F(r*r,b+1)<=3]
   small=max(r for r in cand if r<=b//2)+a-2
   large=[r for r in cand if r>b//2]
   cap=(b-1)*(18-(b-2))
   tmax=min(K,cap//(min(large)-1)) if large else 0
   vals=[min(t*Q+(K-t)*small+comb(K-t,2),(cap+K*(a-1)+K*Q)//2)
         for t in range(tmax+1)]
   assert max(vals)<need
   print(a,b,A,max(vals),need)
   continue
  ordinary=b-1-2*A
  tmax=16-(b-2)
  feasible=[]
  for t in range(tmax+1):
   for half in range(K-t+1):
    if half and F(17-A,4)>3:continue
    cmax=A*(2*t+half)+K*(a-1)+(18-(b-2))*ordinary
    for c in range(cmax+1):
     l=need-c
     if 0<=l<=comb(K,2) and c+2*l<=K*Q:feasible.append((t,half,c,l,cmax))
  if feasible:
   assert (a,b) == (2,15)
   # The only case saturates the small leaf and every ordinary-right capacity.
   assert feasible==[(3,6,79+2*A,28-A,79+2*A)]
   # With the small leaf selected and p_b=1, at most one ordinary-right
   # leaf is missed by each large low. Its low-degree cap is at most one.
   minimum_high=2*A+1+max(0,ordinary-1)
   lcap=comb(K-3,2)+3*(Q-minimum_high)
   assert lcap<28-A
   print(a,b,A,lcap,28-A,"low-edge test")
  else:
   print(a,b,A,"mixed budgets reject",need)
assert found==[(1,16),(2,15),(3,14),(4,13)]
