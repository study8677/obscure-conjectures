from fractions import Fraction as F
from math import comb,ceil
SCALE=1000000
BUD=F(36,5)-F(120,26)
def emit(t,a,b,r,m,p,c):
    if c>BUD or m<1:return
    for k in ([m] if p else range(1,m+1)):
        pc=c if p else max(c,F(k,9))
        if pc<=BUD:print(t,a,b,r,k,p,int(pc*SCALE))
for v in range(2,86):
    for a in range(1,min(v//2,6)+1):
        b=v-a
        if v>=26 and a==1:
            if b<=35:emit('B',a,b,v-1,b,int(b+1>9),F(a*b,v))
            continue
        for p in range(7):
            def cap(n,d):
                if v>=26:d=min(d,36)
                return max(k*d+(n-k)*min(8 if k==p else 9,d) for k in range(min(n,p)+1))
            N=min(a*b,cap(a,b),cap(b,a))
            if N>=v-1:emit('B',a,b,v-1,N,p,F(a*b,v))
for r in range(3,17):
    for p in range(7):
        h=max(0,r-11)
        missing=max(ceil(F(max(0,r-p)*h,2)),ceil(F(r*max(0,r-p-1)*h,2*(r-2))))
        N=comb(r,2)-missing
        if p==1:N=min(N,max(5*(r-1),(9*r+min(11,r))//2))
        if N>=r:emit('O',r,0,r,N,p,F(r,4))
for r,c in [(6,F(4,3)),(7,F(3,2)),(8,F(2))]:
    for p in range(7):emit('E',r,0,r,r*(r+1)//2,p,c)
for r in range(2,17):
    for petals in range(1,r):
        v=r-petals
        for a in range(1,v+1):
            if a==1 and r>13:continue
            for p in range(7):emit('P',a,petals,r,a*(v-a)+2*petals,p,F(a))
