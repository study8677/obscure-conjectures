from fractions import Fraction as F
from ast import literal_eval
from json import load
from sys import argv
w=load(open(argv[1]))['separator']
assert len(w)==7 and all(type(x) is int for x in w)
def dot(x,y):return sum(a*b for a,b in zip(x,y))
mu=F(2,21);alpha=F(13,84)
assert alpha==1-F(12,16)-mu
def legal(low,r,p):
 d=F(7 if low else 12,16)
 return F(r)-F(r*r,11)+(F(r)-11*(F(p,16)+mu))**2/(11*(1+11*alpha)) <= (3 if low else 2)-d-mu
C=[]
for r in range(12):
 for p in range(r-2 if r<11 else 4,10):
  if legal(True,r,p):C.append((1,0,r,r*r,r*p,p,p*p))
for p in range(-2,13):
 if legal(False,0,p):C.append((0,1,0,0,0,p,p*p))
assert len(C)==63 and min(dot(w,c)for c in C)==0
b=(196,108,198,1298,1716,-132,3216)
assert dot(w,b)==-5914
print('63 E9-feasible feature columns; target separator pairing -5914')
R=[literal_eval(l)for l in open(argv[2])]
assert len(R)==42
rem=[m for m in R if max(m[:2])<=10]
assert len(rem)==40
assert set(R)-set(rem)=={(1,11,0,0,0,18),(3,11,0,0,0,16)}
print('host weight 11 excluded; 40 marked modes remain')
