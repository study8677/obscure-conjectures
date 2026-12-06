from math import isqrt,gcd
from collections import Counter
from re import fullmatch
def rows(path):
    for row in open(path):
        if not row.rstrip().endswith(': retain'):continue
        m=fullmatch(r'survivor (\d+) (\d+) (\d+) integer \((\d+), (\d+), (\d+)\) \((\d+), (\d+), (\d+)\) (\d+) : retain',row.strip())
        if m is not None:yield tuple(map(int,m.groups()))
def model(t,i,jh=None):
    n,l,h,a,b,c,r,s,z,H=t
    ds=l,h;nb=n-H,H;V=b*c;D=n*(a-b)*(a-c)
    deg=ds[i]
    A=tuple(n*(d*d+(1-b-c)*d+V)-V for d in ds)
    g=gcd(n,V)
    diag=A[i]//g;D//=g
    C=[]
    for j,other in enumerate(ds):
        cap=isqrt(A[i]*A[j])
        for p in range(-cap+(cap-V)%n,cap+1,n):
            for edge in (0,1):
                cd=(p+V)//n-(b+c-deg-other)*edge
                if max(0,deg+other-2*edge-n+2)<=cd<=min(deg,other)-edge:
                    C.append((j,p//g,edge))
    e=[nb[0]-int(i==0),nb[1]-int(i==1),deg,-diag,D*diag-diag*diag,(deg-a)*diag]
    E=[[int(j==0),int(j==1),edge,p,p*p,p*edge] for j,p,edge in C]
    if jh is not None:
        e.append(jh)
        for row,(j,p,edge) in zip(E,C):row.append(j*edge)
    return E,e,C

def admissible_high(t,i):
    n,l,h,a,b,c,_,_,_,H=t
    d=(l,h)[i];S=a+b+c;P=a*b+a*c+b*c;Q=a*b*c
    m=S*(d*d+d)-P*d+Q-Q//n
    for j in range(max(0,d-(n-H)+int(i==0)),min(d,H-int(i==1))+1):
        tr=d**3+2*d*d+d*l+(h-l)*j-m
        if 0<=tr<=d*(d-1) and tr%2==0:yield j

