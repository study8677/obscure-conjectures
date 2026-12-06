from fractions import Fraction as F
from math import comb,ceil
n,d,h,a,b,c=288,45,46,8,36,48
z=F(b*c,n)
q=lambda x:x*x+(1-b-c)*x+b*c-z
DL,D=q(d),q(h)
N=int(DL+z);E=int(DL+2*d-b-c+z)
EH=int(D+2*h-b-c+z)
W=max(x for x in range(d) if (x-(d+h-b-c+z))**2<=D*DL)
W0=max(x for x in range(d+1)if(x-z)**2<=D*DL)
assert (N,E,EH,W,W0)==(18,24,34,28,21)
for k,A,B in [(22,3,23),(22,4,22),(24,2,22)]:
    T=702-k//2
    TH=comb(A-1,2)+comb(B-1,2)
    target=T-TH
    Rmin=2*target-k*W
    P=[]
    for r in range(A):
        for s in range(B):
            x=B+r-s
            if r+s>W or (r+1<A and r+1>W0) or (s+1<B and s+1>W0):continue
            if x*(A+B-x)>3*(A+B):continue
            assert s+1<=4 or s+1>=B-2
            P.append((r,s))
    sparse=max(r+s for r,s in P if s+1<=4)
    dense=max(r+s for r,s in P if s+1>=B-2)
    s0=ceil(F(Rmin-k*sparse,dense-sparse))
    clique_max=E-2*(B-2)+B+2
    assert clique_max==E-(B-4)+2
    assert s0>clique_max
    if 2*(B-2)-B>N:
        print(k,A,B,'dense count at least',s0,'clique size at most',clique_max,'EXCLUDED')
        continue
    assert B==22 and B-4==N
    assert all(r==0 for r,s in P if s==B-3)
    capB=(B-1)*(EH-B+2)
    s1=capB//(B-3)
    if s0>s1 or (B-3)*s1+sparse*(k-s1)<Rmin:
        print(k,A,B,'restricted dense profiles cannot meet one-low triangle budget','EXCLUDED')
        continue
    for u in range(s0,s1+1):
        v=k-u
        rmax=(B-3)*u+sparse*v
        if rmax<Rmin:continue
        E_need=target-rmax
        Eg_min=max(0,u-(B-1)//2)
        degcap=u*(W-(B-3))
        bound=max((e+min(u*v,degcap-2*e)+comb(v,2)for e in range(Eg_min,min(comb(u,2),degcap//2)+1)),default=-1)
        assert bound<E_need
        print(k,A,B,'dense',u,'two-low upper',bound,'required',E_need,'EXCLUDED')
print('All three large-host modes excluded.')
