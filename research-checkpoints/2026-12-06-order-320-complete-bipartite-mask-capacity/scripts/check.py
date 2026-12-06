from fractions import Fraction as F
from math import comb

ROWS=((38,4,32,40,72),(46,4,40,48,60),(50,8,40,52,84),(58,4,52,60,108))
EXPECTED=(set(),{(3,9),(3,11)},set(),{(3,10),(3,12),(3,14)})
for (h,a,b,c,H),expected in zip(ROWS,EXPECTED):
    off=F(b*c,320)
    def p(x):return x*x+x-(b+c)*x+b*c-off
    ph,pl=p(h),p(h-1)
    S=max(j for j in range(321) if (j-off)**2<=ph*pl)
    cost=ph-(S-off)
    mix=S+2*h-1-(b+c)
    I=h**3+3*h*h-(a+b+c)*(h*h+h)+(a*b+a*c+b*c)*h-a*b*c+F(a*b*c,320)
    J=b+c-2*h-off
    found={}
    for A in range(1,4):
        for B in range(A,H//A+1):
            k=c-A-B
            if not 0<=k<=h or k*cost>a*ph or (I-k)%2:continue
            R0=F(320,c)-F(A*B,A+B)
            if R0<=0:continue
            T0=comb(A-1,2)+comb(B-1,2)
            T=(I-k)/2
            D0=(A-1)*(ph-(A-2+J))+(B-1)*(ph-(B-2+J))
            L=max(T-T0-comb(k,2),2*(T-T0)-k*mix,D0-(a*ph-k*cost))
            required=A*B*L
            budget=A*B*k
            modes=[]
            for m,n,full in ((A,B,True),(B,A,False)):
                for i in range(1,m+int(full)):
                    sq=i-F(i*i,A+B)+(1-F(i*n,A+B))**2/R0
                    if sq>3:continue
                    z=i*n
                    x=z*(n+i-2)
                    bound=320-H if sq<=1 else min(320-H,int(2/(sq-1)))
                    modes.append((z,x,bound*comb(m,i)))
            rem=budget; best=F(0)
            for z,x,q in sorted(modes,key=lambda r:F(r[1],r[0]),reverse=True):
                uses=min(rem,z*q)
                rem-=uses
                best+=F(uses*x,z)
            if rem or best<required:
                found[A,B]=(budget,required,best,rem)
    assert set(found)==expected
    print(f'row {h-1}/{h}, roots {a},{b},{c}: {len(found)} component exclusions')
    for (A,B),(budget,need,best,rem) in sorted(found.items()):
        print(f'  K{A},{B}: mixed incidence {budget}; required={need}; upper={best}; unfillable incidence={rem}')
