from fractions import Fraction as F
from math import comb
n,d,h,a,b,c=240,27,28,6,20,30
z=F(b*c,n)
q=lambda x:x*x+(1-b-c)*x+b*c-z
D=q(h);E=int(D+2*h-b-c+z);N=int(D+z)
W=max(w for w in range(d) if (w-(d+h-b-c+z))**2<=D*q(d))
delta=D+d+h-b-c+z-W
T0=F(h**3+3*h*h-((a+b+c)*(h*h+h)-(a*b+a*c+b*c)*h+a*b*c*(1-F(1,n))),2)
assert (E,N,W,delta,T0)==(18,12,13,4,F(447,2))
K=int(a*D/delta)
assert K==14
survive=[]
for k in range(K+1):
    T=T0-F(k,2)
    if T.denominator!=1:continue
    m=h-k
    assert m>=15 and m>N and m%2
    for A in range(1,(m+2)//2+1):
        B=m+2-A
        if B>max(E,N)+2:continue
        U,V=A-1,B-1
        e=comb(U,2)+comb(V,2)
        rcap=U*min(k,E-(A-2))
        scap=V*min(k,E-(B-2))
        need=max(T-e-comb(k,2),2*(T-e)-W*k)
        if min(k*W,rcap+scap)<need:continue
        pairs=[(r,s) for r in range(U+1) for s in range(V+1)
          if r+s<=W and r-F(r*r,A)+s-F(s*s,B)+(1-F(r,A)-F(s,B))**2/(F(1,A)+F(1,B))<=c-d]
        P={(0,0)}
        for _ in range(k):
            P={(p+r,q+s) for p,q in P for r,s in pairs if p+r<=rcap and q+s<=scap}
        cap=max((r+s for r,s in P),default=-1)
        print(k,A,B,'mixed triangle lower/upper',need,cap)
        if cap>=need:survive.append((k,A,B))
print('ordinary modes',survive)
assert survive==[(13,1,16)]
print('Cut at 140 highs:',13*140,c*140*(n-140)//n)
assert 13*140>c*140*(n-140)//n
assert 84%16!=0
