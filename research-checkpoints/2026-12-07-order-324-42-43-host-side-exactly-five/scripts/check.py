from fractions import Fraction as F
from collections import defaultdict
options=defaultdict(dict)
def add(r,n,q):
    if 1<=n<=188:
        options[r][n]=min(options[r].get(n,10**9), q)
def ep(n):return min(42,2*((n-1)//2))
for r in range(1,24):
    v=r+1
    for a in range(1,v//2+1):
        b=v-a
        for p in (0,1):
            # Each base vertex has degree of this parity.
            cap=min(a*(b-(b-p)%2),b*(a-(a-p)%2))
            for n in range(r,cap+1):
                if n%2==a*p%2==b*p%2:add(r,n,F(a*b,v))
    if r<=12:
        for p in (0,1):
            for n in range(r,r*(r-1-(r-1-p)%2)//2+1):
                if r*p%2==0:add(r,n,F(r,4))
    if r<=7:
        for n in range(r,r*(r+1)//2+1): add(r,n,F(n,2+min(22,ep(n))))
    if r==8:
        for n in range(8,37): add(r,n,max(F(2),F(n,2+ep(n))))
    if 2<=r<=8:
        for a in range(1,r):
            v=r-a
            for s in range(1,v+1):
                for n in range(r-a-1+2*a,s*(v-s)+2*a+1):add(r,n,F(s))
dp=[{0:F(0)}]
for r in range(1,24):
    u=dp[-1].copy()
    for k in range(1,r+1):
        for a,c in options[k].items():
            for b,d in dp[r-k].items():
                if a+b>188:continue
                u[a+b]=min(u.get(a+b,10**9),c+d)
    dp.append(u)
t=4
triples=[]
for s in range(23,47):
    v=s+t
    for p in (0,1):
        cap=min(t*(s-(s-p)%2),s*(t-(t-p)%2))
        for N in range(v-1,min(188,cap)+1):
            if N%2 != s*p%2 or N%2 != t*p%2:
                continue
            if F(s*t,v)+dp[50-v].get(188-N,10**9)<=F(36,5):
                triples.append((s,p,N,(272+2*N-45*t)//(s-t)))
assert len(triples)==20
assert min(s for s,p,N,k in triples)==32
assert all(p==0 for s,p,N,k in triples)
assert min(N for s,p,N,k in triples)==122
assert max(k for s,p,N,k in triples)==12
assert F(4*32+4,9)>F(36,5)
assert 0<F(36,5)-4<F(36,5)
for m in range(3):
    assert 1-F(3*m,36)>0
    assert F(9,36)*(3-m+F(m*m,36))<(1-F(3*m,36))**2
print('20 four-side host triples: even, s >= 32, N >= 122, k <= 12 with at most two marks')
print('No four-side realization; smaller side exactly five')
