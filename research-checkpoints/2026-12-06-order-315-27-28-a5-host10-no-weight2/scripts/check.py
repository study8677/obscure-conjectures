from fractions import Fraction as F
from ast import literal_eval
from sys import argv
h=F(97,84)
for H in range(4,11):
 row=[]
 for r in (1,2):
  ok=[x for x in range(-2,13)
      if F(r)-F(r*r,H)+(r-H*(F(x,16)+F(2,21)))**2/(H*(1+H*F(13,84)))<=h]
  assert not ok or max(ok)<16-H
  row.append(max(ok)if ok else None)
  if H>=5:
   if r==2:assert not ok
   elif ok:assert max(ok)<=7
 print(H,16-H,*row)
assert 276-18*9-9*12==6
for A in (4,6,8):
 assert 276-9*12-(20-A)*9==9*A-12 and 7*(A-1)<9*A-12
assert 3*8<24+6 and 18-11<9
S=[literal_eval(l)for l in open(argv[1])]
rem=[x for x in S if x[:2]!=(2,10)]
assert len(S)==40 and len(rem)==38
print('a weight-ten host has no weight-two ports; 38 marked modes remain')
