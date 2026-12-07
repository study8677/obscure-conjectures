from fractions import Fraction as F

# Number of marks on each side, and signed sums on those sides.
types=[(0,0,0,0),(1,0,1,0),(0,1,0,1),(2,0,2,0),
       (0,2,0,2),(1,1,1,1),(1,1,1,-1),(1,1,-1,1)]

for b in range(10,81):
    for a in range(1,b):
        v=a+b
        if v<18 or v%2:
            continue
        alpha=F(v-1,b)
        beta=F(b*(b-2)-a*(a-1),v*(b-2))
        assert beta>=0
        for qa,qb,sa,sb in types:
            T=sa-sb
            q=qa+qb-F(T*T,v)
            w=sa-F(a*T,v)
            sector=qb-F(sb*sb,b)
            d=q-alpha*w-beta*sector
            if qa==2:
                assert d==-F(2,v) and 15-9*q<0
            else: assert d>=0

cases=[
 (39,3,37,39,F(392577,185000)),(39,8,42,84,F(35343,6250)),
 (39,5,45,81,F(191507,53750)),(39,6,48,84,F(880819,207000)),
 (39,8,36,84,F(397304,70125)),(39,10,12,82,F(1577,220)),
 (35,9,25,125,F(103787,16422)),(35,10,22,110,F(167,24)),
]
for M,a,b,m,t in cases:
    v=a+b
    alpha=F(v-1,b)
    beta=F(b*(b-2)-a*(a-1),v*(b-2))
    low=alpha*(F(a*b*M,v)-m)+beta*(9-F(m,b))*(b-1)-F(2*a*(a-1),v)
    assert (2*m+low-9*(v-1)-F((M-9)*a*b*M,325*v))/(M-14)==t
    print(M,(a,b,m),low,t)
