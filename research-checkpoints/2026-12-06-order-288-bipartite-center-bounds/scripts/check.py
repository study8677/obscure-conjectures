from fractions import Fraction as F
from math import isqrt
from functools import lru_cache
import sys

rows=[
 (288,33,34,(4,28,36),(6,66,215),108),
 (288,41,42,(4,36,44),(5,62,220),124),
 (288,45,46,(6,38,48),(4,60,223),48),
 (288,45,46,(8,36,48),(4,44,239),128),
]
expected=[(32006,28688,607),(26538,23543,446),(1522,1358,230),(12663,11493,261)]

def min_sq(count,total):
    lo,remainder=divmod(total,count)
    return (count-remainder)*lo*lo+remainder*(lo+1)*(lo+1)

@lru_cache(None)
def coefficient(u,v):
    s=u+v
    LA=(u+isqrt(12*u))//2
    LB=(v+isqrt(12*v))//2
    ans=None
    for A in range(-LA,LA+1):
        for B in range(-LB,LB+1):
            if 2*abs(A-B)>s:continue
            den=v*A+u*B
            if den<=0:continue
            num=s*(min_sq(u,A)+min_sq(v,B))-(A-B)**2
            if num>3*s:continue
            assert num>0
            if ans is None or num*ans[1]<ans[0]*den:ans=(num,den)
    assert ans is not None
    z=F(*ans)
    assert 0<z<2
    return z

def run(i):
    n,d,h,(a,b,c),mult,H=rows[i]
    cl=F(b*c,n)
    p=lambda x:x*x+(1-b-c)*x+b*c-cl
    D,DL=p(h),p(d)
    off=d+h-b-c+cl
    W=max(x for x in range(d) if (x-off)**2<=D*DL)
    delta=D+off-W
    assert delta>0 and c-d==3 and h-d==1
    cubic=(a+b+c)*(h*h+h)-(a*b+a*c+b*c)*h+a*b*c*(1-F(1,n))
    T0=F(h**3+3*h*h-cubic,2)
    assert T0.denominator==1
    kmax=2*(int(a*D/delta)//2)
    low_high=h-kmax
    rank=n-mult[2]
    r=mult[0];center=F(n,c)
    raw=pass_count=shape_count=0
    for u in range(1,rank+1):
        for v in range(u,rank+2-u):
            S=u+v;C0=F(u*v,S)
            if S<low_high+2 or C0>center:continue
            ll=max(S-1,u*max(1,low_high+2-u),v*max(1,low_high+2-v))
            hh=min(H,u*v)
            if ll>hh:continue
            k=coefficient(u,v)
            upper=(c-b)*(S-1)+F(b*c,n)*C0+(b-a)*min(r,S-1)
            mx=(upper-k*c*C0)/(2-k)
            top=min(hh,mx.numerator//mx.denominator)
            raw+=hh-ll+1
            pass_count+=max(0,top-ll+1)
            shape_count+=int(top>=ll)
            print(u,v,ll,hh,top,k)
    assert (raw,pass_count,shape_count)==expected[i]
    print('input triples',raw,'retained',pass_count,'part-size shapes',shape_count)
if __name__=='__main__':
    run(int(sys.argv[1]))
