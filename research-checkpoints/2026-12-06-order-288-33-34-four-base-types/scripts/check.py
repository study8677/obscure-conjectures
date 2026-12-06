from fractions import Fraction as F
from math import comb

d,h,n=33,34,288
a,b,c=4,28,36
z=F(b*c,n)
D=lambda v:v*v+(1-b-c)*v+b*c-z
W=max(k for k in range(d+1) if (k-(d+h-b-c+z))**2<=D(d)*D(h))
C=max(D(d)+z,D(d)+2*d-b-c+z)
T0=(h**3+3*h*h-((a+b+c)*(h*h+h)-(a*b+a*c+b*c)*h+a*b*c*(1-F(1,n))))/2
assert (W,C,T0)==(22,20,405)
rmin=lambda k,t:2*(T0-t)-(W+1)*k
for u,v in ((5,7),(6,6)):
    H=u*v;k=36-u-v
    T=comb(u-1,2)+comb(v-1,2)
    need=H*(rmin(k,T)-8*k)
    upper=0
    for pd,(s,w) in enumerate(((u,v),(v,u))):
        for j in range(1,s+1-pd):
            eta=j-F(j*j,u+v);size=j*w
            if eta>3:continue
            excess=size*(w+j-2-8)
            if excess<=0:continue
            cap=min(1 if size>C else 180,int(F(2)/(eta-1)) if eta>1 else 180)
            upper+=comb(s,j)*cap*excess
    assert need>upper
    print(f'K{u},{v}: needed gain {need}; upper bound {upper}.')
for s in (7,8):
    k=34-2*(s-2)
    T=2*comb(s-2,2)+s-2
    one=int(F(2)/(F(s,4)-1))
    types=[(comb(s,2),1,2*(s-2)),(comb(s-1,2),s-2,2*(s-3))]
    baseline=s-2
    upper=baseline*k+sum((r-baseline)*m*min(one,1 if size>C else 180) for size,m,r in types)
    need=rmin(k,T)
    assert need>upper
    print(f'K{s}: one-low triangles need {need}; upper bound {upper}.')
