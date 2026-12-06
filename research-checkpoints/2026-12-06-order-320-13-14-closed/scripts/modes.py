from math import comb
from fractions import Fraction as F
n,d,h,a,b,c=320,13,14,2,10,16
j=F(b*c,n)
norm=lambda x:x*x+(1-b-c)*x+b*c-j
def cap(i,jj,e):
    off=j+(i+jj-b-c if e else 0)
    return max(x for x in range(n) if x<=off or (x-off)**2<=norm(i)*norm(jj))
assert (norm(h),norm(d),j)==(F(11,2),F(7,2),F(1,2))
assert (cap(h,h,1),cap(h,h,0),cap(h,d,1))==(8,6,5)
assert norm(h)-(5-(h+d-b-c+j))==2
assert a*norm(h)==11 and (h-a)*norm(h)+h*(2*h-b-c+j)==101
for k in (1,3,5):
    for A in range(1,11):
        B=16-k-A
        if not A<=B<=10:continue
        U,V=A-1,B-1
        e=comb(U,2)+comb(V,2)
        z=min(5*k,U*min(k,10-A)+V*min(k,10-B))
        t=e+min(z+comb(k,2),(z+5*k)//2,5*k)
        target=(101-k)//2
        print(k,A,B,t,target)
        assert t<target
