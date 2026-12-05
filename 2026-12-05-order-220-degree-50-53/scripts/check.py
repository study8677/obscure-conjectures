from fractions import Fraction as F
from math import comb
N,d,h,H=220,50,53,128
a,b,c=5,44,55
z=F(b*c,N)
dl,dh=[x*x+x-(b+c)*x+b*c-z for x in (d,h)]
W=h+d-b-c+z
mixed_cap=max(i for i in range(d+1) if (i-W)**2<=dl*dh)
edge_cap=int(2*h-b-c+z+dh)
nonedge_cap=int(z+dh)
cost=dh+W-mixed_cap
kmax=int(a*dh//cost)
assert (mixed_cap,edge_cap,nonedge_cap,kmax)==(29,42,35,12)
upper=max(edge_cap,nonedge_cap)+2
lower=H-2*upper
T0=F(h**3+3*h*h-((a+b+c)*(h*h+h)-(a*b+a*c+b*c)*h+a*b*c*(1-F(1,N))),2)
print('high host weight range',lower,upper,'T0',T0)
for B in range(lower,upper+1):
    for A in range(1,4):
        k=h+2-A-B
        if not 0<=k<=kmax or k%2: continue
        T=T0-F((h-d)*k,2)
        e=comb(B-1,2)+comb(A-1,2)+A-1
        c=(B-1)*max(0,edge_cap-(B-3))+(A-1)*k
        l=comb(k,2)
        print(A,B,k,T,e,c,l,'gap',T-e-c-l)
        assert T>e+c+l
assert all((B-2)%2==0 for B in range(lower,upper+1) if B%2==0)
