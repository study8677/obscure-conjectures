from fractions import Fraction as F
from itertools import combinations_with_replacement

def cost(m,t,u,p):
    return u+p-F((u-p)**2,m+t)+(1-F(t*u+m*p,m+t))**2/(8-F(m*t,m+t))

nonwhole=[]
for m in range(6,10):
    for ds in combinations_with_replacement((8,10,12,14,16,18,20,22),m):
        E=sum(ds)
        if E%4 or E>61: continue
        t=E//4
        if max(ds)>t:continue
        if 8 in ds:
            if max(ds)>10:continue
            n8=ds.count(8); n10=ds.count(10)
            if n10 and n8<3:continue
            if 0<n10<4 and 10*n10>t:continue
        nonwhole.append((m,t,ds))
assert nonwhole==[(6,12,(8,)*6),(6,15,(10,)*6),(7,14,(8,)*7)]
# For the all-eight nonwhole case all larger pairs overlap.
for m in (6,7):
    t=2*m
    assert 16>t
    assert min(z-F(z*z,m+t) for z in range(5,3*m-8))>3
    allowed=[(u,p) for u in range(m) for p in range(t+1)
             if (not p or m-u>=4) and cost(m,t,u,p)<=3]
    assert all(u<=3 and p<=3 and (u<3 or p==0) for u,p in allowed)
assert F(53,6)<F(248,28) and F(17,2)<F(248,28)
assert 12%2==0 and all(d*(12-d)>12 for d in range(2,11))
print('nonwhole: three residual rosters, including two all-eight and one all-ten')
print('all-eight nonwhole ratio caps 53/6 and 17/2 are below 62/7; order-12 complement impossible')

for m in range(6,10):
    n=m+18
    # In the chosen gauge f is the number of minus-one small coordinates.
    for u in range(4,m):
        for f in range(11):
            for p in range(19-f):
                assert u+p+f-F((u+f-p)**2,n)>3
    assert all(cost(m,18,3,p)>3 for p in range(19))
    assert all(cost(m,18,u,p)>3 for u in range(3) for p in range(4,19))
assert 8*28<248 and 10*26<272
assert 12*24==288 and cost(6,18,2,0)==F(40,21)
assert 5*int(2/(cost(6,18,2,0)-1))<24
print('whole: at most 2 large ones and 3 small ones for every low; min large degree >=12')
print('whole all-twelve: at most ten low neighbors on any large star, but needs 24')
print('no pure degree-four high component in the degree-37/38 row')
