from fractions import Fraction as F
from math import comb
N,d,h,H=225,50,53,86
a,b,c=4,45,55
z=F(b*c,N)
dl,dh=[x*x+x-(b+c)*x+b*c-z for x in (d,h)]
W=h+d-b-c+z
mixed_cap=max(i for i in range(d+1) if (i-W)**2<=dl*dh)
edge_cap=int(2*h-b-c+z+dh)
nonedge_cap=int(z+dh)
kmax=int(a*dh//(dh+W-mixed_cap))
assert (mixed_cap,edge_cap,nonedge_cap,kmax)==(33,43,37,14)
upper=max(edge_cap,nonedge_cap)+2
lower=H-upper
T0=F(h**3+3*h*h-((a+b+c)*(h*h+h)-(a*b+a*c+b*c)*h+a*b*c*(1-F(1,N))),2)
print('high host weight range',lower,upper,'T0',T0)
for B in range(lower,upper+1):
    for A in (1,2):
        k=h+2-A-B
        T=T0-F((h-d)*k,2)
        if not 0<=k<=kmax or T.denominator!=1:continue
        e=comb(B-1,2)+comb(A-1,2)+A-1
        cc=(B-1)*max(0,edge_cap-(B-3))+(A-1)*k
        gap=T-e-cc-comb(k,2)
        print('ordinary',A,B,k,'gap',gap)
        assert gap>0
attach=[B for B in range(lower,upper+1) if B%2==0]
assert [(x,y) for x in attach for y in attach if x<=y and x+y==H]==[(42,44)]
for B in attach:
    k=h+2-B
    T=T0-F((h-d)*k,2)
    m=B-2
    e=comb(m,2)-(B//2-1)
    cc=m*(edge_cap-(B-4))
    gap=T-e-cc-comb(k,2)
    print('attached',B,k,'gap',gap)
    assert gap>0
