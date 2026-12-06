from math import comb
# Parameters from least-root projector, degree 37/38, n=240, roots 6,30,40.
n,d,h,a,b,c=240,37,38,6,30,40
z=b*c//n;assert b*c%n==0
D=h*h+(1-b-c)*h+b*c-z;DL=d*d+(1-b-c)*d+b*c-z
E=D+2*h-b-c+z;N=D+z
W=max(w for w in range(d) if (w-(d+h-b-c+z))**2<=D*DL)
delta=D+d+h-b-c+z-W
T0=(h**3+3*h*h-((a+b+c)*(h*h+h)-(a*b+a*c+b*c)*h+a*b*c*(n-1)//n))//2
assert (D,E,N,W,delta,T0)==(17,28,22,23,4,481)
K=a*D//delta
initial=[]
for k in range(0,K+1,2):
    m=h-k;J=m+2;T=T0-k//2
    if m>N or J>max(N,E)+2:continue
    assert k>N-m
    for t in range(1,J//2+1):
        d0=J-2*t
        if 1+t+d0>12:continue
        r1=min(W,t-1+d0)
        if r1<t-1:continue
        r2=max((2*(t-1)+j for j in range(d0+1) if 1+d0-j<=3 and 2*(t-1)+j<=W),default=-1)
        C=min(k*r1+min(k,N-m)*max(0,r2-r1),d0*min(k,E-(m-1))+2*(t-1)*min(k,E-(m-2)))
        e=comb(m,2)-(t-1)
        if e+min(C+comb(k,2),(C+k*W)//2,k*W)>=T:initial.append((J,t,d0))
assert all(t>=5 and (d0==0 or d0>=2) for J,t,d0 in initial)
# If an attached component had ordinary edges, half-integral coordinates
# would leave at most seven base vertices after the first ≥5 attachments.
# Only one attached host would force a base star with leaves of odd
# weight, violating even endpoint parity; two hosts require ≥13 axes.
pure=[(J,t) for J,t,d0 in initial if d0==0]
assert pure==[(22,11),(20,10),(18,9),(16,8)]
out=[]
for J,t in pure:
    m=J-2;k=h-m;T=T0-k//2;e=comb(m,2)-(t-1)
    for f in range(min(k,N-m)+1):
        if f and m>W:continue
        C=(k+f)*(t-1)
        l=T-e-C
        if C>m*(E-(m-2)) or not 0<=l<=comb(k,2) or C+2*l>W*k:continue
        s=k-f;P=comb(2*s,2);Z=t*s*s
        edges=min(P,(6*P-Z)//2)
        upper=t*f*(d-J)+(t-6)*edges+6*P-Z
        print(J,f,'weighted low-edge lower/upper',J*l,upper)
        if J*l<=upper:out.append((J,f))
assert out==[(18,5),(18,6),(16,8)]
print('remaining pure attachment profiles',out)
