from fractions import Fraction as F
from math import comb
from itertools import combinations_with_replacement
n,d,h,a,b,c,H=240,27,28,2,24,30,48
z=F(b*c,n);q=lambda x:x*x+(1-b-c)*x+b*c-z
D=q(h);E=int(D+2*h-b-c+z);N=int(D+z)
W=max(w for w in range(d) if (w-(d+h-b-c+z))**2<=D*q(d))
delta=D+d+h-b-c+z-W
T0=F(h**3+3*h*h-((a+b+c)*(h*h+h)-(a*b+a*c+b*c)*h+a*b*c*(1-F(1,n))),2)
K=int(a*D/delta)
assert (E,N,W,delta,T0,K,a*D,c-d)==(22,20,19,2,291,17,34,3)
O=[];S=[]
for k in range(K+1):
    T=T0-F(k,2)
    if T.denominator!=1:continue
    m=h-k
    assert m>=12 and m%2==0
    for A in range(1,(m+2)//2+1):
        B=m+2-A
        if B>max(E,N)+2:continue
        U,V=A-1,B-1
        e=comb(U,2)+comb(V,2)+U
        if e+k*W<T:continue
        if U*max(0,E-k-U)>a*D-k*delta:continue
        pure=lambda J:m>N or J>N+2
        C=U*min(k,E-(A-(2 if pure(A) else 3)))+V*min(k,E-(B-(2 if pure(B) else 3)))
        if e+min(C+comb(k,2),(C+k*W)//2,k*W)>=T:O.append((k,A,B))
    J=m+2
    if m>N or J>max(E,N)+2:continue
    for t in range(1,J//2+1):
        d0=J-2*t
        assert k>N-m
        if F(1+t+d0,4)>3:continue
        r1=min(W,t-1+d0)
        if r1<t-1:continue
        r2=max((2*(t-1)+j for j in range(d0+1) if 1+d0-j<=3 and 2*(t-1)+j<=W),default=-1)
        C=k*r1+min(k,N-m)*max(0,r2-r1)
        C=min(C,d0*min(k,E-(m-1))+2*(t-1)*min(k,E-(m-2)))
        e=comb(m,2)-(t-1)
        if e+min(C+comb(k,2),(C+k*W)//2,k*W)>=T:S.append((J,t,d0))
print('initial ordinary',O)
print('initial attachments',S)
assert O==[(8,1,21),(8,2,20),(10,1,19),(10,2,18),(12,1,17),(12,2,16),(14,1,15),(16,1,13),(16,7,7)]
assert {(J,t) for J,t,d0 in S if d0==0}=={(14,7),(16,8),(18,9),(20,10),(22,11)}
def stars(J,k,other):
    L=[r for r in range(1,J+1) if r-F(r*r,J+1)<=3]
    light=max(r for r in L if 2*r<=J+1)
    heavy=min(r for r in L if 2*r>J+1)
    gap=W-(light+k-2+other)
    assert gap>0
    low=(k-int((a*D-k*delta)//gap))*(heavy-1)
    high=(J-1)*min(k,E-(J-2))
    return low,high
surv=[]
for k,A,B in O:
    if A==1:
        lo,hi=stars(B,k,0)
        print('pure star',B,'mixed contribution lower/upper',lo,hi)
        if lo<=hi:surv.append(B)
    if A==2:
        lo,hi=stars(B,k,1)
        assert lo>hi
        print('pure connector host',B,'mixed contribution lower/upper',lo,hi)
        possible=[t for J,t,d0 in S if J==B and d0>0]
        assert min(possible)>=B-11
        for t in possible:
            # No half-coordinate low can select the marked ordinary edge.
            # Light lows select ≤3 from this host, and full lows ≥max(B−2,2t+1).
            gap=W-(3+k-1)
            budget=a*D-k*delta
            hi=(B-1)*(E-(B-2))+2*t
            R=max(B-2,2*t+1)
            for ll in range(min(k,int(budget//gap))+1):
                lo=(k-ll)*(R-1)
                if ll*gap==budget:lo+=2*ll
                assert lo>hi,(B,t,ll,lo,hi)
        print('attached connector host',B,'excluded for t in',possible)
assert surv==[13]
assert (16+16)//2+2>12 and 16+16-4>d
surv=[]
for J,t,d0 in S:
    if d0:continue
    m=J-2;k=h-m;T=T0-F(k,2);e=comb(m,2)-(t-1)
    for f in range(min(k,N-m)+1):
        if f and m>W:continue
        C=(k+f)*(t-1)
        l=T-e-C
        if C>m*(E-(m-2)) or not 0<=l<=comb(k,2) or C+2*l>W*k:continue
        s=k-f;P=comb(2*s,2);Z=t*s*s
        edges=min(P,(6*P-Z)//2)
        upper=t*f*(d-J)+(t-6)*edges+6*P-Z
        print('cocktail',J,f,'weighted low-edge lower/upper',J*l,upper)
        if J*l<=upper:surv.append(J)
assert set(surv)=={14}
types=[13,14]
assert not any(sum(z)==H for u in range(1,H//13+1) for z in combinations_with_replacement(types,u))
print('No partition of 48 into surviving ordinary component sizes',types)
