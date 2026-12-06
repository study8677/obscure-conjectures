from fractions import Fraction as F
from math import comb
n,d,h,a,b,c,H=240,33,34,2,30,36,40
z=F(b*c,n);q=lambda x:x*x+(1-b-c)*x+b*c-z
D=q(h);E=int(D+2*h-b-c+z);N=int(D+z)
W=max(w for w in range(d) if (w-(d+h-b-c+z))**2<=D*q(d))
delta=D+d+h-b-c+z-W
T0=F(h**3+3*h*h-((a+b+c)*(h*h+h)-(a*b+a*c+b*c)*h+a*b*c*(1-F(1,n))),2)
K=int(a*D/delta)
assert (E,N,W,delta,T0,K)==(28,26,25,2,F(909,2),21)
O=[];S=[]
for k in range(K+1):
    T=T0-F(k,2)
    if T.denominator!=1:continue
    m=h-k
    assert m>=13 and m%2==1
    for A in range(1,(m+2)//2+1):
        B=m+2-A
        if B>max(E,N)+2:continue
        U,V=A-1,B-1
        e=comb(U,2)+comb(V,2)
        if e+k*W<T:continue
        if U*max(0,E-k-U)>a*D-k*delta:continue
        # In absence of a purity certificate, an attached neighbor can
        # miss one extra high in the common host.
        purity=lambda J:m>N or J>N+2
        c1=U*min(k,E-(A-(2 if purity(A) else 3)))+V*min(k,E-(B-(2 if purity(B) else 3)))
        if e+min(c1+comb(k,2),(c1+k*W)//2,k*W)>=T:
            O.append((k,A,B))
    A=m+2
    if m>N or A>max(E,N)+2:continue
    for t in range(1,A//2+1):
        D0=A-2*t
        assert D0%2 and k>N-m
        if F(1+t+D0,4)>c-d:continue
        single=min(W,t-1+D0)
        if single<t-1:continue
        both=max((2*(t-1)+j for j in range(D0+1) if 1+D0-j<=c-d and 2*(t-1)+j<=W),default=-1)
        v=k*single+min(k,N-m)*max(0,both-single)
        v=min(v,D0*min(k,E-(m-1))+2*(t-1)*min(k,E-(m-2)))
        e=comb(m,2)-(t-1)
        if e+min(v+comb(k,2),(v+k*W)//2,k*W)>=T:S.append((A,t,D0))
print('ordinary modes',O)
print('attachment modes (host, pairs, ordinary)',S)
assert all((A==1 and B%2==0) or (A==2 and B in (19,21,23,25)) for k,A,B in O)
assert {B for k,A,B in O if A==1}==set(range(14,27,2))
for B in sorted({B for k,A,B in O if A==1}):
    k=h-(B-1)
    M=[r for r in range(1,B+1) if r-1<=W and r-F(r*r,B+1)<=c-d]
    light=max(r for r in M if 2*r<=B+1)
    heavy=min(r for r in M if 2*r>B+1)
    gap=W-(light+k-2)
    assert gap>0
    lo=(k-int((a*D-k*delta)//gap))*(heavy-1)
    hi=(B-1)*min(k,E-(B-2))
    print('pure star',B,'mixed contribution lower/upper',lo,hi)
    assert lo>hi
big=sorted({B for _,A,B in O if A==2})
assert all(D0>=1 for _,_,D0 in S)
pairs=[(A,B) for A in big for B in big if A<=B and A+B==H]
assert pairs==[(19,21)] and 3*min(big)>H
a0,b0=pairs[0]
A={D0 for J,_,D0 in S if J==a0}|{a0}
B={D0 for J,_,D0 in S if J==b0}|{b0}
assert A&B=={1}
assert F((1+(b0-1)//2+1),4)==c-d
assert N-(b0-2)<h-(b0-2)
print('only 19/21 hosts remain, each with one ordinary edge')
print('single-incidence norm at 21-host is 3; its connector has non-binary product at 19-host')
