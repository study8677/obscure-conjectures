from math import comb
from fractions import Fraction as F
SHAPES=[(1,13),(1,15),(1,17),(2,12),(2,14),(2,16),(3,11),(3,13),(3,15),(4,10)]
for p,q in SHAPES:
 if p<2:continue
 k=28-p-q
 rmax=min(p,25//q)
 assert rmax<=2 and 2*q>12
 Rmax=min(k,1 if q>12 else 16-q if q>10 else k)
 S=[s for s in range(1,min(q,25//p)+1) if F(s)-F(s*s,p+q)<=3]
 small=0
 while small+1 in S:small+=1
 large=[s for s in S if s>small]
 if large:assert p*(2*min(large)-q)>12
 extra=max(large,default=small)-small
 cmax=max((q-1)*R+(min(R,p-1) if rmax==2 else 0)
             +(k-R)*(p+small-2)+(extra if R<k else 0) for R in range(Rmax+1))
 e=comb(p-1,2)+comb(q-1,2)
 cmin=422-2*e-15*k
 assert cmax<cmin
 print((p,q),'rmax',rmax,'Rmax',Rmax,'small_s',small,'large_s',large,'mixed_lower',cmin,'mixed_upper',cmax)

q,k=15,12
t=211-k//2;e=comb(q-1,2);w=14
need=2*(t-e)-k*w
excess=q*need-3*q*k
R=[r for r in range(q+1) if F(r)-F(r*r,q+1)<=3]
assert R==[0,1,2,3,4,12,13,14,15] and excess==360
# A type r=15 forbids r>=13 by high intersection alone; r=12 is
# forced adjacent and that would exceed the mixed-edge bound at any shared high.
assert 15+13-q>12 and 15+12-q>10 and 15-1+1>w
# At r=14, two additional large types would each have >=11 selected highs
# in the r=14 subset, forcing two adjacencies and a shared high.
assert 14+14-q>12 and 14+12-q>10 and 2*(14+12-q)>14 and 14-1+2>w
# At r=13, three other r=13 types all adjacent share a high with the mark.
assert 13+13-q>10 and 13-3*(q-13)>0 and 13-1+3>w
assert F(12)-F(12**2,q+1)==3 and F(12*13,q+1).denominator!=1
extra=lambda r:r*(r-4)
assert max(extra(15),extra(14)+extra(13),3*extra(13))<excess
vals=[r for r in R if (12*r)%(q+1)==0]
assert vals==[0,4,12]
assert all(F(r)-F(r*r,q+1)==3 for r in vals if r)
print('K15 mixed lower',need,'large-incidence excess required',excess,
      'forced r=12; possible r',vals,'therefore isolated')
ways=[(a,b) for a in range(61//13) for b in range(61//17) if 13*a+17*b==60]
assert ways==[(2,2)]
print('remaining all-complete decomposition:',ways)
