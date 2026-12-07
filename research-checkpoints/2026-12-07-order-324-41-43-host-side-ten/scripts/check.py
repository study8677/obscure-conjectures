from fractions import Fraction as F
from math import ceil
assert F(172,45)+4>F(36,5)
retained=[]
for t in range(10,43):
    for s in range(max(t,26-t),86-t):
        C=F(s*t,s+t)
        if C>F(36,5):
            continue
        for p in range(1,7):
            def cap(a,b):
                return max(k*min(b,36)+(a-k)*min(8 if k==p else 9,b)
                           for k in range(min(p,a)+1))
            maxn=min(172,cap(t,s),cap(s,t),
                    s*t-ceil(F((s-1)*(t-9)+(t-p)*(s-9),2)))
            for n in range(s+t-1,maxn+1):
                j=172-n
                cost=max(F(j,9 if p==6 else 45),F(1,2) if j else 0)
                if C+cost<=F(36,5):
                    retained.append((s,t,p,n))
assert retained==[(24,10,6,172),(25,10,6,172)]
print('Remaining size-ten shapes:',retained)
print('No large ordinary bipartite base has smaller side eleven or more.')
