from fractions import Fraction as F
from math import ceil
rows=[(294,16,19,(1,14,21),(6,177,110),30),(294,23,26,(1,21,28),(6,182,105),2),(294,24,26,(2,21,28),(6,140,147),6)]
for n,d,h,(a,b,c),multiplicities,H in rows:
    assert d<h and 0<H<n
    assert sum(multiplicities)==n-1
    roots=(a,b,c)
    assert sum(x*i for x,i in zip(multiplicities,roots))==(n-H)*d+H*h
    z=F(b*c,n)
    diag=lambda x:x*x+(1-b-c)*x+b*c-z
    D,DL=diag(h),diag(d)
    off=d+h-b-c+z
    W=max(i for i in range(d) if (i-off)**2<=D*DL)
    deg=[]
    for x,y,A,C in [(d,h,DL,H),(h,d,D,n-H)]:
        delta=A+off-W
        kmax=min(x,C,int(a*A/delta)) if delta>0 else min(x,C)
        kmin=max(0,x-(n-C-1))
        Bx=(a+b+c)*(x*x+x)-(a*b+a*c+b*c)*x+a*b*c*(1-F(1,n))
        T0=F(x**3+3*x*x-Bx,2)
        deg.append([k for k in range(kmin,kmax+1) if (T0-F((x-y)*k,2)).denominator==1])
    print('row',n,d,h,(a,b,c),H,'mixed cap',W,'class degrees',deg)
    if not all(deg):
        print('EXCLUDED empty class')
    else:
        lo=max((n-H)*min(deg[0]),H*min(deg[1]),ceil(F(a*H*(n-H),n)))
        hi=min(c*H*(n-H)//n,(n-H)*max(deg[0]),H*max(deg[1]))
        assert lo>hi
        print('EXCLUDED incompatible cut',lo,hi)
