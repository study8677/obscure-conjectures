from fractions import Fraction as F
from math import comb
n,d,h,a,b,c,H=288,45,46,8,36,48,128
z0=F(b*c,n)
q=lambda x:x*x+(1-b-c)*x+b*c-z0
D,DL=q(h),q(d)
of=d+h-b-c+z0
W=max(i for i in range(d)if(i-of)**2<=D*DL)
W0=max(i for i in range(d+1)if(i-z0)**2<=D*DL)
N,E=int(DL+z0),int(DL+2*d-b-c+z0)
EH=int(D+2*h-b-c+z0)
assert W==28 and W0==21 and (N,E,EH)==(18,24,34)
assert c*H*(n-H)//n<28*H
def convex(m,n):
    if n==0:
        assert m==0
        return 0
    lo,r=divmod(m,n)
    return (n-r)*comb(lo,2)+r*comb(lo+1,2)

for A,B in [(1,21),(2,20),(3,19)]:
    k=26
    T=(1404-k)//2
    goal=T-comb(A-1,2)-comb(B-1,2)
    cap=(B-1)*(EH-B+2)
    P=[(r,s) for r in range(A) for s in range(B) if
       (B+r-s)*(A+B-(B+r-s))<=3*(A+B) and (r+1==A or r+1<=W0) and
       (s+1==B or s+1<=W0) and r+s<=W]
    assert all(s+1<=4 or s+1>=B-2 for r,s in P)
    sp=max(r+s for r,s in P if s+1<=4)
    mx=[max(r+s for r,s in P if s+1==j) for j in (B-2,B-1,B)]
    Rmin=2*goal-k*W
    assert Rmin>9*max(mx)+(k-9)*sp # in particular the dense set exceeds nine
    attempts=0;best=None
    for x in range(k+1):
        for y in range(k-x+1):
            for z in range(k-x-y+1):
                u=x+y+z;l=k-u
                bs=(B-3)*x+(B-2)*y+(B-1)*z
                if bs>cap:continue
                if B==21 and (y>7 or z>1):continue
                if B==20 and (z>6 or (z and y+z>8) or (z>=2 and y+z>6)):continue
                emin=(comb(y+z,2)+x*z if B==21 else
                      (comb(z,2)+y*z+(comb(y,2) if z else 0) if B==20 else comb(z,2)))
                for R in range(bs,min(mx[0]*x+mx[1]*y+mx[2]*z,W*u)+1):
                    need=goal-R-sp*l
                    if 2*need+R+sp*l>W*k:continue
                    for ed in range(emin,comb(u,2)+1):
                        f=max(0,need-comb(l,2)-ed)
                        if f>min(u*l,W*u-R-2*ed):continue
                        attempts+=1
                        gap=convex(f,l)-((N-(B-4))*comb(u,2)+(E-N)*ed)
                        if best is None or gap<best:best=gap
                        assert gap>0
    assert attempts and best>0
    print((k,A,B),'aggregate states rejected',attempts,'minimum positive common-neighbor gap',best)
print('Every mode with k<=26 has been excluded, contradicting the cut.')
print('EXCLUDED')
