from fractions import Fraction as F
mu=F(71,84)
assert F(10)/mu<12 and F(10)/mu>=11
u=(1,1,1,0,-1,-1,-1,0,0,0,0)
assert sum(u)==0
assert 2*sum(u[i]*u[(i+1)%11]for i in range(11))>sum(x*x for x in u)
assert 426**2>271*606
for A,B in [(3,7),(4,6),(5,5)]:
 assert mu*F(A*B,A+B)>1
 for c in range(1,min(A,B)):
  assert mu*F(A+B-c,4)>1
print('unmarked components: only 9-cliques; no exceptional component')
print('marked base-degree pairs: (5,7), (6,6), (7,7), with no unmarked edges in those components')
