from ast import literal_eval
from itertools import combinations_with_replacement
from sys import argv
def masks(J,r,t):
 D=lambda x:3*(J+1)-(J+1)*x+x*x
 return [(o,e,(J+1)*(e-o)+r*t)
  for o in range(max(0,r+t-J),min(r,t)+1)for e in (0,1)
  if o<=(12 if e else 9) and ((J+1)*(e-o)+r*t)**2<=D(r)*D(t)]
for J,rs in [(14,(11,14)),(13,(10,11,13))]:
 light=[r for r in range(J+1) if 3*(J+1)-(J+1)*r+r*r>=0 and (r<=11 or r==J)]
 assert light==list(range(5))+list(rs)
 for r,t in combinations_with_replacement(rs,2):
  print(J,r,t,masks(J,r,t))
assert masks(14,11,11)==[(8,0,1),(9,1,1)]
assert masks(14,11,14)==[(11,1,4)] and not masks(14,14,14)
assert 4*7<36 and 14-2-7==5
assert 276-13*5-14*9-7-3*14==36
assert 276-12*4-16*9-3*16==36
assert 276-12*4-14*9-2*8-3*14>=36
assert 9+4*6<36 and 5*7<36
for m,b in [(0,5),(1,4),(2,3)]:
 assert 3*b-b//2<=13-2*m <3*(b+1)-(b+1)//2
 assert 6*(b-1)<36 if m==0 else 6*b+7*(m-1)<36
R=[literal_eval(l)for l in open(argv[1])]
assert len(R)==48
rem=[x for x in R if max(x[:2])<=12]
assert len(rem)==45
assert set(R)-set(rem)=={(2,14,0,0,0,14),(1,13,0,0,0,16),(3,13,0,0,0,14)}
print('weights 13 and 14 excluded; 45 marked modes remain')
