from fractions import Fraction as Q
from math import comb
assert all(Q(b*(10*b+1),11*b+1)+Q(166-11*b,16)>11 for b in (3,5))
assert [(x,y) for x in range(1,7) for y in range(1,12)
        if (l:=17-x-y) in (1,3,5)
        if (h:=comb(x-1,2)+comb(y-1,2)+(6-x)*(x-1)+(11-y)*(y-1))
        <=(123-l)//2<=h+comb(l,2)] == [(2,10),(3,9),(4,8),(5,7)]
assert all((123-(6-d))//2-(45+comb(d-1,2))<=14 for d in (1,3,5))
print('PASS: all leaf-state bounds and endpoint pairs.')
