from fractions import Fraction as F
from math import comb
def node(w,s,t):
    k=39-w;b=s+2*w-29-t
    j=F(7,8)+F(1,s)-F(22,28); mid=3-F(1,8)-F(18,28)
    C=[];U=[]
    for r in range(1,s+1):
        for a in range(max(-4,19-b,r-4 if r<s else -4),min(19,r+w-s+k-9)+1):
            q=F(a*a,28*22);v=F(r,s)-F(a,28)-F(1,8)
            m=r-F(r*r,s)+v*v/j
            if q>F(18,28) or m>mid:continue
            norm=q+m+F(1,8);cap=min(248,int(2/(norm-1))) if norm>1 else 248
            C.append((r,a,cap*comb(s,r)))
            U.append([r,r*(r-1),r*a,r*(19-a),1])
    e=[s*k,s*(s-1)*(32-w),s*(35*22-21*w-s+t),s*b,248]
    return C,U,e

