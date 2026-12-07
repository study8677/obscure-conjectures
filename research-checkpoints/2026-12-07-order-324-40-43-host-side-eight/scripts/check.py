from fractions import Fraction as F
from math import ceil
assert F(230,45)+F(18,5)>F(36,5)
retained=[]
for t in range(9,42):
    for s in range(max(t,35-t),83-t):
        C=F(s*t,s+t)
        if C>F(36,5):
            continue
        for p in range(1,7):
            def cap(a,b):
                return max(k*min(b,36)+(a-k)*min(8 if k==p else 9,b)
                           for k in range(min(p,a)+1))
            maxn=min(230,cap(t,s),cap(s,t),
                    s*t-ceil(F((s-1)*(t-9)+(t-p)*(s-9),2)))
            for n in range(s+t-1,maxn+1):
                j=230-n
                cost=max(F(j,9 if p==6 else 45),F(1,2) if j else 0)
                if C+cost<=F(36,5):
                    retained.append((s,t,p,n))
assert retained==[(35,9,6,230),(36,9,6,230)]
print('Remaining size-nine shapes:',retained)
print('No large ordinary bipartite base has smaller side ten or more.')
for s,t,p,n in retained:
    assert n>5*s+(t-5)
    assert (1-F(6,s+t))*(9*s+36*t-2*n)>930-2*n-9*(82-s-t)
print('Both size-nine shapes violate the frame trace; smaller side at most eight.')
