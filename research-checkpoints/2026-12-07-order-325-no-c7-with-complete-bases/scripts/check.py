from fractions import Fraction as F
from itertools import combinations
from math import comb

# Existing odd star cap, and complete non-star part-size cap.
pairs=[(1,j)for j in (7,9,11,13)]+[(i,j)for i in range(3,10,2)
       for j in range(i,10,2)if i+j>=8]
assert sorted((a,b)for a,b in pairs if a+b<=8)==[(1,7),(3,5)]
for a,b in pairs:
    v=a+b
    for s in (a,b):
        for k in range(1,s+1):
            q=F(k)-F(k*k,v)
            if q<=1:
                assert k==1 or k==v-1
    assert F(2,v)<F(1,2)
    qa=F(1,2)-F(b,v);qb=F(1,2)-F(a,v)
    assert qa==-qb
    signs=(1,)*a+(-1,)*b
    for i,x in enumerate(signs):
        for j,y in enumerate(signs):
            assert F(int(i==j))-F(x*y,v)+F(x*y,v)==int(i==j)
        assert F(b if x>0 else a,v)+x*qa==F(1,2)

def C(n,k):
    return comb(n,k)if 0<=k<=n else 0
def K(j,d):
    return sum((-1)**r*C(d,r)*C(7-d,j-r)for r in range(j+1))
assert [2*K(2,d)+K(3,d)for d in (0,2,4,6)]==[77,-3,-3,13]
assert (96//3)==32 and 39-14-32//2==9

for a,b in ((1,7),(3,5)):
    signs=(1,)*a+(-1,)*b
    valid=[]
    for side in (range(a),range(a,a+b)):
        for k in range(len(side)+1):
            for S in combinations(side,k):
                ss=set(S)
                for z in (F(-3,2),F(-1,2),F(1,2),F(3,2)):
                    co=[int(i in ss)+s*z for i,s in enumerate(signs)]
                    if any(abs(x)!=F(1,2)for x in co)or sum(co)!=0:continue
                    valid.append(ss)
    assert valid==[set(s)for s in combinations(range(a,a+b),4-a)]
    for S,T in combinations(valid,2):
        assert 3-(4-a)+len(S&T)==a-1+len(S&T)
    print((a,b),'combinatorial owner capacity',7 if a==1 else 1)
print('Krawtchouk values',77,-3,-3,13,'minimum needed owner marks',9)
