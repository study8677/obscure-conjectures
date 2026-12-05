from itertools import product
from random import Random
from compact_frames import minimum_over_caps
r=2;K=2;n=8
rng=Random(257)
for _ in range(1000):
    ub=[rng.randrange(4) for i in range(n)]
    L=[rng.randrange(-2,4) for i in range(K,n-r)]
    U0=[rng.randrange(-2,4) for i in range(K,n-r)]
    U=[({i:1},v) for i,v in enumerate(ub)]
    U.extend(({j:1,j%K:-1},d) for j,d in enumerate(U0,K))
    U.extend(({j:-1,j%K:1},-a) for j,a in enumerate(L,K))
    c=[rng.randrange(-3,4) for i in range(n)]
    t=None
    for x in product(*(range(a+1) for a in ub)):
        if all(a<=x[j]-x[j%K]<=d for j,(a,d) in enumerate(zip(L,U0),K)):
            val=sum(u*v for u,v in zip(c,x))
            t=val if t is None else min(t,val)
    for b in (-15,-1,0,1,9,t,t-1 if t is not None else None):
        if b is None:continue
        assert minimum_over_caps([(dict(enumerate(c)),b)],U,n,K,r,[(0,1)]) == (t is None or t>b)
print('1000 independent exhaustive random cap systems agreed.')
