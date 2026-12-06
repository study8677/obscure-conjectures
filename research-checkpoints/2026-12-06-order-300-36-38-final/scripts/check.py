from fractions import Fraction as F
from math import comb
n,d,h,H=300,36,38,110
a,b,c=5,30,40
m=(4,80,215)
assert sum(m)==n-1
assert sum(x*y for x,y in zip((a,b,c),m))==H*h+(n-H)*d
z=F(b*c,n);q=c-d;g=h-d
p=4+h-2*(c-b)-z
l=q*q+d-q*(c-b)-z
assert (z,p,l)==(4,18,8)
# T from the diagonal of Q^3-(2c-a-b)Q^2+(c-a)(c-b)Q=(abc/n)J.
T0=F(a*b*c,n)+(2*c-a-b)*(4+h)-2*(c-a)*(c-b)-8-6*h
assert T0==974 and g==2
N=int(p+z); E=int(p-4+(c-b)+z)
W=max(t for t in range(d+1) if (t+2+q-(c-b)-z)**2<=p*l)
cost=p-(W+2+q-(c-b)-z)
assert (N,E,W,cost)==(22,28,20,6)
K=int(a*p/cost)
assert K==15 and h-K==23
survivors=[];trials=0
for k in range(K+1):
    T=(T0-g*k)/2
    assert T==487-k
    for A in range(1,(40-k)//2+1):
        B=40-k-A
        if B>30:continue
        trials+=1
        U=comb(A-1,2)+comb(B-1,2)+A-1
        if U+W*k<T:continue
        if (A-1)*max(0,E-k-(A-1))>a*p-k*cost:continue
        R=0
        for J in (A,B):
            r=max(i for i in range(1,min(J,W+1)+1)
                  if i*(J+1-i)<=q*(J+1))
            R+=min((J-1)*min(k,E-(J-2)),k*(r-1))
        if U+min(R+comb(k,2),(R+W*k)//2,W*k)>=T:
            survivors.append((k,A,B,U,R))
assert survivors==[(15,1,24,253,138)]
assert H%24==14
print("All mixed degrees 0 through 15 tested; ordinary shapes:",survivors)
print("110 highs are not a multiple of 24.")
