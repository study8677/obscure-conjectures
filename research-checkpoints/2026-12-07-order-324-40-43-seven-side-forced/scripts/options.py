from fractions import Fraction as F
from math import comb, ceil
SCALE=1000000
BUD=F(36,5)
def emit(t,a,b,r,m,p,c):
    if m<1:return
    for k in ([m] if p else range(1,m+1)):
        pc=c if p else max(c,F(k,9))
        if pc<=BUD:
            print(t,a,b,r,k,p,int(pc*SCALE))
for v in range(2,35):
    for a in range(1,v//2+1):
        b=v-a
        for p in range(7):
            def cap(n,d):
                return max(k*d+(n-k)*min(8 if k==p else 9,d) for k in range(min(n,p)+1))
            N=min(a*b,cap(a,b),cap(b,a))
            if N>=v-1:emit('B',a,b,v-1,N,p,F(a*b,v))
for r in range(3,21):
    for p in range(7):
        h=max(0,r-11)
        missing=max(ceil(F(max(0,r-p)*h,2)),ceil(F(r*max(0,r-p-1)*h,2*(r-2))))
        N=comb(r,2)-missing
        if p==1:N=min(N,max(5*(r-1),(9*r+min(11,r))//2))
        if N>=r:emit('O',r,0,r,N,p,F(r,4))
for r,c in [(6,F(4,3)),(7,F(3,2)),(8,F(2))]:
    for p in range(7):emit('E',r,0,r,r*(r+1)//2,p,c)
for r in range(2,21):
    for petals in range(1,r):
        v=r-petals
        for a in range(1,v+1):
            if a==1 and r>17:continue
            for p in range(7):emit('P',a,petals,r,a*(v-a)+2*petals,p,F(a))
for s in range(33,70):
 for p in (1,2):
    cap=min(2*s,70 if p==2 else 43)
    if cap>=s+1:emit('D',2,s,s+1,cap,p,F(2*s,s+2))
for s in (34,35):emit('S',1,s,s,s,1,F(s,s+1))
for s in range(32,81):
 for p in (1,2,3):
    cap=min(3*s,35*p+8*(3-p))
    if cap>=s+2:emit('G',3,s,s+2,cap,p,F(3*s,s+3))
for s in range(31,80):
 for p in (1,2,3,4):
    cap=min(4*s,35*p+8*(4-p))
    if cap>=s+3:emit('F',4,s,s+3,cap,p,F(4*s,s+4))
for s in range(30,78):
 for p in range(6):
    cap=min(5*s,35*p+8*(5-p))
    if cap>=s+4:emit('V',5,s,s+4,cap,p,F(5*s,s+5))
for s in range(29,77):
 for p in range(7):
    cap=min(6*s,35*p+8*(6-p))
    if cap>=s+5:emit('Y',6,s,s+5,cap,p,F(6*s,s+6))
