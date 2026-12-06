from ast import literal_eval
from fractions import Fraction as F
from itertools import product
from sys import argv
assert min(276-9-11*(A-1)-9*k-2*k-2*c for A,k,c in [(4,16,0),(4,16,3),(6,14,5),(8,12,7)])==44
assert 4*7<44
assert F(14,4)>3 and F(11,4)<3
assert [a for a in range(12)if (2*a-7)**2<=31]==[1,2,3,4,5,6]
assert all(abs(F(e)-F(11,4)+F(d,2))>=F(1,4)for d,e in product(range(12),(0,1)))
assert F(11,4)-F(2,2)-F(1,4)>1
for f in range(3):
 B=10-2*f
 for tag,up in [('negative present',7*f+6+(B+1-1)),('1 or 6',7*f+6+B-1),
                ('2 or 5',7*f+5*5+2*(B-5)),('3 or 4',7*f+4*B)]:
  assert B>=5 and up<44
  print(f,tag,up)
R=[literal_eval(l)for l in open(argv[1])]
assert len(R)==38
assert len([r for r in R if max(r[:2])<=9])==34
print('host weight 10 excluded; 34 marked modes remain')
