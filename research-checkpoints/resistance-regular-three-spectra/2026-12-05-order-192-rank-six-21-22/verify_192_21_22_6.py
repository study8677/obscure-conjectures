"""Integer/rational fixtures for the high-component exclusion."""
from math import comb
from fractions import Fraction as Q
from itertools import product
n,d,e,x,y,z=192,21,22,4,16,24
qlo,qhi=4,8
assert 5**2<=qlo*qhi<6**2 and (x*qhi)//(qhi-5)==10
s=x+y+z;p=x*y+x*z+y*z;v=x*y*z
m3=s*e*(e+1)-p*e+v-Q(v,n)
B=m3-e*(e+1)**2
assert e*(e-1)-B==276
# Zero-low boundary in a bipartite base would yield exactly 138 high triangles.
assert all(comb(a-1,2)+comb(23-a,2)!=138 for a in range(1,24))
# For a leaf, at most 17 at the other endpoint before high-only triangles exceed the bound.
assert [b for b in range(1,24) if 24-1-b in (2,4,6,8,10) and comb(b-1,2)<=(276-(23-b))//2]==[13,15,17]
# Both sides have two nonleaf vertices, so 8<=A,B<=16.
for A in range(8,13):
 B=24-A
 for a in range(2,A+1):
  b=22-a
  if not 2<=b<=B:continue
  F=comb(a-1,2)+comb(b-1,2)+(A-a)*(a-1)+(B-b)*(b-1)
  assert F+2*2+comb(2,2)<137
# In the single-bridge case, the only center pairs with sum 22.
assert [(t,u) for t in range(2,23) for u in (13,15,17) if t+u==22]==[(5,17),(7,15),(9,13)]
assert all(Q(b*(12*b+1),13*b+1)-Q(17*b,24)>1 for b in (5,7,9))
print("PASS: rank-six ordinary-base inequalities.")

from e67_centers_187 import gram, roots
from sympy import Matrix, Rational
for t,arms,bound,expected in [
 (6,(2,2,1),Rational(21,8),{2:Rational(4,3),4:Rational(4,3),5:2}),
 (7,(2,3,1),Rational(23,8),{5:Rational(3,2),2:2})]:
 G=gram(arms);A=G.inv();M={}
 for q in product(range(3),repeat=t):
  zz=Matrix(q);qnorm=(zz.T*A*zz)[0]
  if 0<qnorm<=bound:
   assert sum(q)==1
   M[q.index(1)]=qnorm
 assert M==expected
 R=roots(G);assert len(R)=={6:72,7:126}[t]
 for j,qnorm in M.items():
  V=Matrix([r for r in R if r[j]==1]);Q0=V*G*V.T
  if t==6 and qnorm==2:assert V.rows==20
  if t==6 and qnorm==Rational(4,3):
   assert V.rows==16 and all(sum(Q0[u,v]==1 for v in range(16))==10 for u in range(16))
  if t==7 and qnorm==Rational(3,2):
   assert V.rows==27 and all(sum(Q0[u,v]==1 for v in range(27))==16 for u in range(27))
  if t==7 and qnorm==2:
   assert V.rows==32 and all(sum(Q0[u,v]==-1 for v in range(32))==1 for u in range(32))
assert Q(5,6)+Q(3,8)>1 and Q(2)+Q(140,22)>8
print("PASS: dominant center and root-slice checks.")
