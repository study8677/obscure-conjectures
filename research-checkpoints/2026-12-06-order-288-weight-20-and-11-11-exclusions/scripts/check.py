from math import comb
# Degree pair 45/46, roots 8,36,48: mixed edge cap 28.
W=28;k,A,B=24,4,20
P=[(r,s)for r in range(A)for s in range(B)if (B+r-s)*(A+B-(B+r-s))<=3*(A+B) and r+s<=W]
assert all(s+1<=4 or s+1>=18 for r,s in P)
sp=max(r+s for r,s in P if s+1<=4)
mx=[max(r+s for r,s in P if s+1==j) for j in (18,19,20)]
assert sp==5 and mx==[17,19,21]
goal=(1404-k)//2-comb(A-1,2)-comb(B-1,2)
best=-1
for x in range(k+1):
    for y in range(k-x+1):
        for z in range(7):
            u=x+y+z;l=k-u
            if l<0 or z and y+z>8 or z>=2 and y+z>6:continue
            bs=17*x+18*y+19*z
            if bs>(B-1)*(34-B+2):continue
            for R in range(bs,min(17*x+19*y+21*z,W*u)+1):
                for e in range(comb(z,2)+z*y+(comb(y,2) if z else 0),comb(u,2)+1):
                    C=W*u-R-2*e
                    if C<0:continue
                    E=e+min(C,u*l)+comb(l,2)
                    rs=R+sp*l
                    best=max(best,rs+min(E,(k*W-rs)//2))
assert best==513 and goal==516
print('4/20 at mixed degree 24: upper',best,'required',goal,'EXCLUDED')
k,A,B,t=26,11,11,10
TH=comb(A-1,2)+comb(B-1,2)+t
need=2*((1404-k)//2-TH)-k*W
Rmax=20+16*(k-1)
assert Rmax==420 and need==450
print('11/11 at mixed degree 26: upper',Rmax,'required',need,'EXCLUDED')
