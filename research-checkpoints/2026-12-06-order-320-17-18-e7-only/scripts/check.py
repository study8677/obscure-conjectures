from fractions import Fraction as F
from math import comb
n,a,b,c,d,h = 320,4,12,20,17,18
shift=F(b*c,n)
norm=lambda x:x*x+(1-b-c)*x+b*c-shift
def cap(i,j,edge):
    off=shift+((i+j-b-c) if edge else 0)
    return max(s for s in range(320) if s-off<=0 or (s-off)**2<=norm(i)*norm(j))
assert (norm(h),norm(d),shift)==(F(21,4),F(5,4),F(3,4))
assert (cap(h,h,1),cap(h,h,0),cap(h,d,1),cap(d,d,1))==(10,6,6,4)
assert a*norm(h)==21 and norm(h)-(6-(h+d-b-c+shift))==3
assert (h-a)*norm(h)+h*(2*h-b-c+shift)==159
assert F(n,c)==16
surv=[]
for k in (1,3,5,7):
    for A in range(1,13):
        B=20-k-A
        if not A<=B<=12: continue
        U,V=A-1,B-1
        e=comb(U,2)+comb(V,2)
        z=min(6*k,U*min(k,12-A)+V*min(k,12-B))
        bound=e+min(z+comb(k,2),(z+6*k)//2,6*k)
        target=(159-k)//2
        print(k,A,B,bound,target)
        if bound>=target:surv.append((k,A,B,e,z))
assert surv==[(7,1,12,55,0)] and 1+7-2>4
assert 16*(2+max(x for x in (11,13,15,17) if x<=16))==272
H=(60,92,124,156,188,220,252,284)
assert [x for x in H if x>272]==[284]
print('All ordinary modes excluded. E7-only high count at most 272; 284 excluded.')
