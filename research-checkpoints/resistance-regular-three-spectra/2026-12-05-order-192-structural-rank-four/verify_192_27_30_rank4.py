from fractions import Fraction as Q
from math import comb
from itertools import product
from e67_centers_187 import gram,roots
from sympy import Matrix,Rational
n,d,e,x,y,z=192,27,30,2,24,32
m3=(x+y+z)*e*(e+1)-(x*y+x*z+y*z)*e+x*y*z-Q(x*y*z,n)
assert e*(e-1)-(m3-e*(e+1)**2)==632
assert 10**2<=8*14<11**2 and 2*14//(14-10)==7
assert Q(2)+12*Q(1,4)<8
assert all(comb(a-1,2)+comb(31-a,2)!=316 for a in range(1,32))
assert all(comb(a-1,2)+comb(31-a,2)+min(a-1,31-a)<316 for a in range(13,20))
assert 2*comb(15,2)+15==225<316
assert 2*184>8*27
for k,arms,bound,expected in [
 (6,(2,2,1),Rational(59,32),{2:(Rational(4,3),16),4:(Rational(4,3),16)}),
 (7,(2,3,1),Rational(67,32),{5:(Rational(3,2),27),2:(2,32)})]:
 G=gram(arms);A=G.inv();R=roots(G);M={}
 for q in product(range(3),repeat=k):
  v=Matrix(q);t=(v.T*A*v)[0]
  if not 0<t<=bound:continue
  assert sum(q)==1
  j=q.index(1);s=sum(r[j]==1 for r in R)
  M[j]=(t,s)
  assert t>Rational(1,4)+Rational(s,32)
 assert M==expected
assert Q(1,4)+Q(68,32)<4 and Q(1,4)+Q(28,32)<2
print('PASS: rank-four 27/30 arithmetic and root-slice fixtures.')
