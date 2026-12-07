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
expected=[0,0,0,20,102]
for t in range(1,6):
    count=0
    count3=0
    for s in range(max(t,27-t),51-t):
        v=s+t; row=[]; row3=[]
        for p in range(2):
            cap=min(t*(s-(s-p)%2),s*(t-(t-p)%2))
            for n in range(v-1,min(188,cap)+1):
                if n%2!=s*p%2 or n%2!=t*p%2:continue
                if F(s*t,v)+dp[50-v].get(188-n,10**9)<= F(36,5):
                    row.append((p,n))
                    if v<=49 and F(s*t,v)+dp[49-v].get(188-n,10**9)<=F(36,5):row3.append((p,n))
        count+=len(row)
        count3+=len(row3)
        if row: print((t,s), sorted(row), sorted(row3))
    print("side",t,"surviving host triples",count,"with extra ambient dimension used",count3)
    assert count==expected[t-1]
