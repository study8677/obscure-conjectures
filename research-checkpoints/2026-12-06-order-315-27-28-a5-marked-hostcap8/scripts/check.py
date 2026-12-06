from fractions import Fraction as F
from ast import literal_eval
from sys import argv
host=9
def excess(A,k,c):return 276-12*(A-1)-c-9*k-2*k
assert [(A,excess(A,k,c))for A,k,c in [(5,16,4),(7,14,6),(9,12,8)]]==[(5,48),(7,44),(9,40)]
assert 5*(9-3)==30
for f in range(6):
 B=12-2*f
 assert 6*f+3*B+min(B,4)<=40
def res(a,b,d):
 return [F(e)-F(10,4)+F(d,2) for e in (0,1)
         if abs(F(e)-F(10,4)+F(d,2))<=F(1,2)]
allowed=[a for a in range(11)if F((a-3)**2,4)<=4]
assert allowed==list(range(8))
# Against an all-positive half-low, at distance a the other residual is equal,
# opposite, or orthogonal. If collinear its center pairing is fixed.
good=[]
for a in allowed:
 for z in res(0,a,a):
  c=F(a-3,2)
  if z==F(1,2) and c!=F(-3,2):continue
  if z==F(-1,2) and c!=F(3,2):continue
  good.append(a);break
assert good==[3,5]
assert res(1,1,2)==[F(-1,2)] and res(2,2,2)==[F(-1,2)]
for f in range(6):
 assert 6*f+6+3*(12-2*f-1)==39
 assert 6*f+3*(12-2*f)+2+4==42
 assert 6*f+3*(13-2*f)+4==43
print('at twelve axes: maximum 40 only with four omissions; at ten axes: maximum 43')
assert 12-2*5>=2
R=[literal_eval(l)for l in open(argv[1])]
assert len(R)==31
assert len([r for r in R if max(r[:2])<=8])==25
print('marked weight-nine hosts excluded; 25 marked modes remain')
