from math import comb,ceil
from fractions import Fraction as F
k,A,B,W=24,3,21,28
P=[(r,s)for r in range(A)for s in range(B)if (B+r-s)*(A+B-(B+r-s))<=3*(A+B) and r+s<=W]
assert all(s+1<=4 or s+1>=19 for r,s in P)
sp=max(r+s for r,s in P if s+1<=4)
mx=[max(r+s for r,s in P if s+1==j) for j in (19,20,21)]
assert sp==4 and mx==[18,20,22]
T=(1404-k)//2
TH=comb(A-1,2)+comb(B-1,2)
T1=T-TH
Rmin=2*T1-W*k
assert ceil(F(Rmin-sp*k,max(mx)-sp))==13
best=-1; witness=None
for x in range(k+1):
    for y in range(8):
        for z in range(2):
            u=x+y+z;l=k-u
            if l<0:continue
            bs=18*x+19*y+20*z
            if bs>(B-1)*(34-B+2):continue
            for R in range(bs,min(18*x+20*y+22*z,W*u)+1):
                for e in range(comb(y+z,2),comb(u,2)+1):
                    C=W*u-R-2*e
                    if C<0:continue
                    E=e+min(C,u*l)+comb(l,2)
                    rs=R+sp*l
                    total=rs+min(E,(k*W-rs)//2)
                    if total>best:best=total;witness=(x,y,z,R,e)
assert best==498 and T1==499
print('upper',best,'required',T1,'optimizing ledger state',witness)
print('EXCLUDED')
