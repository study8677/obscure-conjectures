from itertools import product
from fractions import Fraction as F
from math import comb
from wedge import run
R=(294,18,19,(3,14,21),(11,61,221),236)
A={(a,b)for b in range(12,15)for a in range(1,15)
   if a<=b and (21-a-b) in (6,8,10,12)}
assert all(a<=3 and b>=12 for a,b in A)
S=run(R,A,True)
assert {(a,b,k)for k,a,b,t in S}=={(1,12,8),(2,13,6),(1,14,6)}
print('Pure large-host modes before global bounds:',S)
assert 2*6==2*7-2 and 99-comb(13,2)>comb(6,2)
print('Degree 14: no coactivation; low edge upper',comb(6,2),'needed',99-comb(13,2))
assert 4-F(4,15)>3 and 5-F(25,15)>3
k13=6
assert 2*k13-(2*7-4)==2
v=max(F(2*r*r+min(5*r,18-2*r),2*r)for r in range(1,5))
assert v*13*k13 < 13*(99-comb(12,2))
print('Degree 13: summed upper',v*13*k13,'needed',13*(99-comb(12,2)))
rs=[r for r in range(13)if F(r)-F(r*r,13)<=3 and (r==0 or (r<=10 and r<=7))]
assert rs==list(range(5))
assert 8*2-(2*7-2)==4
for s in range(5):
 p=F(s)-F(16,13)
 possible={t for t in (0,1)if abs(t-p)<=F(3,13)}
 assert possible==({0}if s==1 else {1}if s==2 else set())
for r,c in ((2,-5),(3,-1)):
 assert [j for j in range(-20,21)if (j-4*r)%13==0 and j*j<=3*(39-13*r+r*r)]==[c]
for n1,n2,n3,n4 in product(range(9),repeat=4):
 if n1+n2+n3+n4!=8:continue
 R=n2+2*n3+3*n4
 E=min(28,11+comb(8-n4,2)+n4*n1)
 if R+E>=43:assert n4<=5
u=lambda r:F(2*r*(r-1)+min(7*r,18-r+comb(r,2)),2*r)
assert [u(r)for r in range(1,5)]==[F(7,2),F(9,2),F(5),F(11,2)]
upper=12*8*5+12*5*F(1,2)
assert upper<12*(98-comb(11,2))
print('Degree 12: summed upper',upper,'needed',12*(98-comb(11,2)))
print('Ordinary base hosts have degree at most 11.')
