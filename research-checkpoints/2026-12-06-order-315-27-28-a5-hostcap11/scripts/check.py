from ast import literal_eval
from fractions import Fraction as F
from itertools import combinations_with_replacement
from sys import argv
J=12
D=lambda x:39-13*x+x*x
def M(r,t):
 return {(o,e,13*(e-o)+r*t)for o in range(max(0,r+t-J),min(r,t)+1)for e in (0,1)if o<=(12 if e else 9)and (13*(e-o)+r*t)**2<=D(r)*D(t)}
assert [r for r in range(13) if D(r)>=0]==[0,1,2,3,4,9,10,11,12]
assert 276-11*3-9-16*9-16*3-2==40
assert 276-11*3-3*9-14*9-14*3==48
for r,t in combinations_with_replacement(range(9,13),2):print(r,t,sorted(M(r,t)))
assert M(10,10)=={(8,0,-4),(8,1,9),(9,1,-4)}
assert M(9,10)=={(7,0,-1),(8,1,-1)}
assert M(9,9)=={(6,0,3),(7,1,3)}
assert M(11,11)=={(10,1,4),(11,1,-9)}
assert M(11,12)=={(11,1,2)}
assert (14*14>16*9 and 10*10>16*3)
assert abs(-4-F(49,17))>9-F(49,17)
assert 96+max(60*m+45*(2*(12-2*m)//3)for m in range(4))<480
assert 77+2*60+5*45<480 and 77+8*45<480 and 77+60+7*45<480
assert 6*6<40 and 5*6+5<40 and 4*60+5*45<480
assert 45*8+60<480
assert 45*7+60*2<480 and 45*6+60*3<480
assert 3*8>2*12-2*2 and 3*7>2*12-2*3
R=[literal_eval(s)for s in open(argv[1])]
assert len(R)==45 and len([r for r in R if max(r[:2])<=11])==42
print('host weight 12 excluded; 42 marked modes remain')
