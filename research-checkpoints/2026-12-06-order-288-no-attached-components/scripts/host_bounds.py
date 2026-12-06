from fractions import Fraction as F
from math import comb

rows=[
 (288,33,34,(4,28,36),(6,66,215),108),
 (288,41,42,(4,36,44),(5,62,220),124),
 (288,45,46,(6,38,48),(4,60,223),48),
 (288,45,46,(8,36,48),(4,44,239),128),
]
def cube_params(n,d,h,a,b,c):
    z=F(b*c,n)
    f=lambda x:x*x+(1-b-c)*x+b*c-z
    D,DL=f(h),f(d)
    off=d+h-b-c+z
    W=max(x for x in range(d) if (x-off)**2<=D*DL)
    N=D+z
    delta=D+off-W
    g=(a+b+c)*(h*h+h)-(a*b+a*c+b*c)*h+a*b*c*(1-F(1,n))
    T0=F(h**3+3*h*h-g,2)
    return D,W,N,delta,T0

for n,d,h,(a,b,c),mult,H in rows:
    D,W,N,delta,T0=cube_params(n,d,h,a,b,c)
    assert delta>0 and N.denominator==1 and h>N
    kmax=int(a*D/delta)
    assert h-kmax>=10 and T0.denominator==1 and h-d==1
    assert h%2==0 and c-d==3
    params=[]
    for p in range(1,12):
        J=2*p
        k=h+2-J
        if not(0<=k<=kmax and k%2==0 and J-2<=N and J<=H):continue
        T=T0-F(k,2)
        TH=comb(J-2,2)-(p-1)
        fulls=[]
        for u in range(min(k,int(N)-(J-2))+1):
            if p==11 and u>0:continue
            R=(k+u)*(p-1)
            l=k-u
            dc=u*max(0,W-(J-2))
            bound=comb(l,2)+(dc+min(dc,u*l))//2
            if R+min(bound,(k*W-R)//2)>=T-TH:
                fulls.append(u)
        if fulls:params.append((J,k,fulls))
    print((d,h,a,H),'global kmax',kmax,'attached-only component caps',int(F(n,c)))
    print('possible (host size, mixed degree, full incidences)',params)
