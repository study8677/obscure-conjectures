from fractions import Fraction as F
from itertools import product
from collections import Counter
budget=F(21,2)-F(107,12)-F(15,10)
assert budget==F(1,12)
counts=Counter()
for x,z in product(range(16),repeat=2):
 if x+z>15:continue
 for y,t in product(range(108),range(0,108,5)):
  if y+t>107 or not x+y+z+t:continue
  if (x+y)%9 or (y+z)%3 or (z+t)%7:continue
  n1,n9,n3,n7,n5=x,(x+y)//9,(y+z)//3,(z+t)//7,t//5
  if x>n1*n9 or y>n9*n3 or z>n3*n7 or t>n7*n5:continue
  p=n1+n3+n5;q=n9+n7
  gap=F(p*q,p+q)-F(x+z,10)-F(y+t,12)
  assert gap>=0
  if gap>budget:continue
  counts['odd',x+z]+=1
  print('odd',x,y,z,t,'charge',gap)
for x,y,z in product(range(0,108,10),range(16),range(0,108,4)):
 if x+z>107 or not x+y+z:continue
 if (x+y)%2 or (y+z)%8:continue
 n10,n2,n8,n4=x//10,(x+y)//2,(y+z)//8,z//4
 if x>n10*n2 or y>n2*n8 or z>n8*n4:continue
 p=n2+n4;q=n8+n10
 gap=F(p*q,p+q)-F(y,10)-F(x+z,12)
 assert gap>=0
 if gap>budget:continue
 counts['even',y]+=1
 print('even',x,y,z,'charge',gap)
print('counts by parity and mixed-18 edges',sorted(counts.items()))
