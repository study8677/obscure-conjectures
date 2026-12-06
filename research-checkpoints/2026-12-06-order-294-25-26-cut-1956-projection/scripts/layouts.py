from itertools import product
from math import lcm
from fractions import Fraction
from next1956_projection import layouts
L=[]
for s in range(7):
 for j in (0,2,3,4,5,6,7):
  for e in range(7):
   if 9*s+8*j+10*e!=62:continue
   if 33+9*s+5*j-j//2+6*e<=85:L.append((s,j,e))
assert L==[(0,4,3),(2,3,2),(4,2,1)]
assert 5*172>3*10*18
assert 34+36+9+6==85
assert lcm(35,10,2)==70 and 70//35%7!=0
assert [s for s in range(-3,4)if s*s%7==0]==[0]
assert Fraction(9,10)<1 and 1-Fraction(9,10)<Fraction(9,10)
assert layouts==[(2,3,2,(2,3)),(2,3,2,(5,)),(4,2,1,(2,3))]
print('rank, parity and exact-norm layout checks passed:',layouts)
