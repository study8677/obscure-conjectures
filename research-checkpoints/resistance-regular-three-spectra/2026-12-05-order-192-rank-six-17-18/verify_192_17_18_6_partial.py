from e67_centers_187 import gram,roots
from sympy import Matrix,Rational
from fractions import Fraction as Q
from itertools import product
from math import comb
assert 7**2<=3*19<8**2 and (4*19)//(19-7)==6
t=18;n=192;x,y,z=4,12,20
B=(x+y+z)*t*(t+1)-(x*y+x*z+y*z)*t+x*y*z-Q(x*y*z,n)-t*(t+1)**2
assert t*(t-1)-B==161
assert [(d,comb(d-1,2)) for d in (14,16,18) if comb(d-1,2)<=(161-(19-d))//2]==[(14,78)]
assert all(comb(13,2)+comb(b-1,2)>(161-(6-b))//2 for b in [5])
for A in range(8,11):
 b0=20-A
 for a in range(2,A+1):
  b=19-a
  if not 2<=b<=b0:continue
  v=comb(a-1,2)+comb(b-1,2)+(A-a)*(a-1)+(b0-b)*(b-1)
  assert v+2<80
assert all(Q(2*k)+Q(156-28*k,17)>Q(48,5) for k in (2,3))
assert Q(2)+Q(130,17)>Q(48,5) and Q(48,5)-2-Q(128,17)==Q(6,85)
assert Q(1,1)-Q(12,17)>0 and (Q(1)-Q(12,17))**2>Q(6,85)
for n,arms,bound,expected in [
 (6,(2,2,1),Rational(67,20),{2:(Rational(4,3),16,10),4:(Rational(4,3),16,10),
                          1:(Rational(10,3),20,7),3:(Rational(10,3),20,7),5:(2,20,9)}),
 (7,(2,3,1),Rational(18,5),{2:(2,32,15),5:(Rational(3,2),27,16),6:(Rational(7,2),35,12)})]:
 G=gram(arms);A=G.inv();R=roots(G);got={}
 for q in product(range(3),repeat=n):
  v=Matrix(q);t=(v.T*A*v)[0]
  if not 0<t<=bound:continue
  assert sum(q)==1
  j=q.index(1);V=Matrix([r for r in R if r[j]==1]);M=V*G*V.T
  deg={sum(M[i,k]==1 for k in range(V.rows)) for i in range(V.rows)}
  assert len(deg)==1
  if n==7 and t==2:assert all(sum(M[i,k]==-1 for k in range(V.rows))==1 for i in range(V.rows))
  got[j]=(t,V.rows,deg.pop())
 assert got==expected
print('PASS: exact ordinary-base and E6/E7 center fixtures.')
