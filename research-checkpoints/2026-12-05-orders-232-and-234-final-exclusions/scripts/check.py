from fractions import Fraction as F
from math import comb
from collections import Counter
rows=[(232,35,38,(5,29,40),(4,28,199),224),
      (234,30,34,(3,26,36),(4,38,191),214)]
for n,d,h,(a,b,c),m,H in rows:
 assert c-h==2 and H<n and sum(m)==n-1
 eig=(a,b,c)
 assert (n-H)*d+H*h==sum(p*q for p,q in zip(eig,m))
 assert (n-H)*d*(d+1)+H*h*(h+1)==sum(p*p*q for p,q in zip(eig,m))
 z=F(b*c,n)
 f=lambda x:x*x+(1-b-c)*x+b*c-z
 D,DL=f(h),f(d)
 assert D>0 and DL>=0
 E=int(D+2*h-b-c+z)
 N=int(D+z)
 W=max(w for w in range(d) if (w-(d+h-b-c+z))**2<=D*DL)
 V=max(E,N)+2
 cut=c*H*(n-H)//n
 T0=F(h**3+3*h*h-((a+b+c)*(h*h+h)-(a*b+a*c+b*c)*h+a*b*c*(1-F(1,n))),2)
 print('order',n,'degrees',d,h,'cut',cut,'kmax',cut//H,'edge, nonedge, mixed caps',E,N,W)
 for k in range(cut//H+1):
    T=T0-F((h-d)*k,2)
    if T.denominator!=1:
        print(k,'triangle parity')
        continue
    deg=h-k
    assert deg>28 and deg>N
    C=Counter()
    for A in range(1,(deg+2)//2+1):
       B=deg+2-A
       if B>V:C['host size']+=1
       else:
          high=comb(A-1,2)+comb(B-1,2)+A-1
          assert high<T-k*W
          C['triangle bound']+=1
    assert sum(C.values())==(deg+2)//2
    print(k,'ordinary modes excluded',dict(sorted(C.items())))
 print('EXCLUDED',n)
