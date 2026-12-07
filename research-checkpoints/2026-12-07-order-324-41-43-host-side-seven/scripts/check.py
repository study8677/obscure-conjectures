from fractions import Fraction as F
from math import ceil
from functools import lru_cache
@lru_cache(None)
def cap(a,b,p):
 v=a+b
 c=4 if v>=30 else 5
 cap=0;arg=None
 for q in range(1,a+1):
    for h in range(4,min(b,36)+1):
        if q>=7 and 2*(h-9)-c>0 and (q-6)*(2*(h-9)-c)**2>q*(q-1)*c*c:continue
        for k in range(min(q,p)+1):
            if k and h<10:continue
            if not k and h>9:continue
            m=k*h+(q-k)*min(8 if k==p else 9,h)+(a-q)*min(3,b)
            if m>cap:cap=m;arg=(q,h,k)
 # q=0 option
 return max(cap,a*min(3,b))
t=8;low=[];allrows=[]
assert F(172,45)+F(4,5)*F(18*8,26)>F(36,5)
for s in range(18,73):
 v=s+t;C=F(s*t,v);D=F(36,5)-C
 lo=ceil(172-45*D)
 if s<=51: assert lo>3*s+5
 else:
   assert lo>s+7
   for A,B,m in [(-1,2,3),(-1,3,4),(-2,2,4),(0,2,4)]:
     assert (1-F(t*A+s*B,v))**2>D*(4-m+F((A-B)**2,v)),(s,A,B,m)
 for p in range(1,7):
  U=min(s*t,172,cap(t,s,p),cap(s,t,p))
  for N in range(max(v-1,lo),U+1):
   j=172-N
   if C+max(F(j,9 if p==6 else 45),F(1,2) if j else 0)>F(36,5):continue
   allrows.append((s,p,N))
   if (1-F(4,v))*(9*s+36*t-2*N)<=187-2*N+9*v-5*D:low.append((s,p,N))
assert len(allrows)==1060 and len(low)==32
assert all((s in (18,19,20) and N<=106) or (68<=s<=72 and N==172)
           for s,p,N in low)
assert F(36,5)-F(18*8,26)<F(5,3)
assert 2*F(10,11)>F(5,3) and 35+2*9<172-106
for s in range(68,73):
    v=s+8;D=F(36,5)-F(8*s,v)
    assert 9*s-172>2*152
    for A,B,m in ((3,-1,4),(3,0,3),(3,1,4),(4,0,4)):
        assert (1-F(8*A+s*B,v))**2>D*(4-m+F((A-B)**2,v))
print(len(allrows),'coarse profiles,',len(low),'after the host trace')
print('The small-s outside budget and large-s low-dot bound exclude all 32.')
print('Surviving trace profiles:',low)
