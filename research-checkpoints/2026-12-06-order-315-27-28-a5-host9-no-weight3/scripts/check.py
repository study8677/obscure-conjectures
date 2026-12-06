from fractions import Fraction as F
from ast import literal_eval
from sys import argv
mu=F(2,21)
d=2-F(12,16)-mu
def possible(H,r):
 return [x for x in range(-2,13) if F(r)-F(r*r,H)+(r-H*(F(x,16)+mu))**2/(H*(1+H*F(13,84)))<=d]
for H in range(3,10):
 A=possible(H,1);B=possible(H,2)
 if H==3:assert max(A)==11 and max(B)==12 and 27-H==24
 else:assert 2*max(A+B)<27-H
 print(H,27-H,max(A,default=None),max(B,default=None))
assert max(possible(9,1))==4 and not possible(9,2)
assert 8*12+18*9+2*4<276
p=[x for x in range(-2,13)
   if F(3,4)+(F(1,2)-(F(x,16)+mu))**2/(1-F(71,84))<=d]
assert max(p)==10 and 4*12+6*10+18*9<276
print('core external high maximum 10; even allowing the closing edge gives total 270 < 276')
R=[literal_eval(l)for l in open(argv[1])]
assert len(R)==34 and len([r for r in R if r[:2]!=(3,9)])==31
print('marked weight-nine hosts have no weight-three port; 31 modes remain')
