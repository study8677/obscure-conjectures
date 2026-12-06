from fractions import Fraction as F
from itertools import product,combinations
from math import isqrt
from root_data import root_data,dot,matvec
A,s,H,R=root_data(6)
AR={x:matvec(A,x) for x in R}
for mark in R:
    U={x for x in R if dot(mark,AR[x])==1}
    assert len(U)==20
    for x in U:
        y=tuple(a-b for a,b in zip(mark,x))
        assert y in U and dot(x,AR[y])==-1
seen=[]
for k in product(*(range(1+isqrt((21*s//12)//H[j][j])) for j in range(6))):
    cost=F(dot(k,matvec(H,k)),s)
    if not F(11,12)<=cost<=F(21,12):continue
    seen.append(cost)
    U=[x for x in R if dot(x,k)==1]
    assert len(U)==16 and 12*cost==16
    E={x:{y for y in U if dot(x,AR[y])==1} for x in U}
    assert all(len(E[x])==10 for x in U)
    assert all(dot(x,AR[y]) in (0,1) for x,y in combinations(U,2))
    assert all(len(E[x]&E[y])==6 for x,y in combinations(U,2) if y not in E[x])
    print(k,cost,len(U))
assert seen==[F(4,3)]*2
assert F(28,36)+F(48,320)==F(167,180)
assert F(167,180)*F(7,6)>1
assert 112-36*3==4 and 16*12<16**2*(F(27,36)+F(48,320))
print('E6 alias class obstruction and E8 center obstruction')
