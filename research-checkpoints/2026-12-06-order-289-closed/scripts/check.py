from fractions import Fraction as F
from math import isqrt
from collections import Counter
from pathlib import Path
import re
from cut import evaluate
def inconsistent(A,b):
    rows=[list(map(F,a))+[F(q)]for a,q in zip(A,b)]
    p=0
    for j in range(len(A[0])):
        i=next((j0 for j0 in range(p,len(rows))if rows[j0][j]),None)
        if i is None:continue
        rows[p],rows[i]=rows[i],rows[p]
        x=rows[p][j];rows[p]=[w/x for w in rows[p]]
        for i in range(p+1,len(rows)):
            if rows[i][j]:
                f=rows[i][j];rows[i]=[s-f*t for s,t in zip(rows[i],rows[p])]
        p+=1
    return any(not any(a[:-1]) and a[-1] for a in rows)
L=[]
for line in Path('certificates/screens-289.txt').read_text().splitlines():
    if not line.endswith(' : retain'):continue
    n,d,h,a,b,c,m,r,s,H=map(int,re.findall(r'\d+',line))
    L.append((n,d,h,(a,b,c),(m,r,s),H))
assert len(L)==4
for row in L:
    if row[1]!=65:
        assert evaluate(row)
        continue
    n,d,h,(a,b,c),multiplicities,H=row
    assert (n,d,h,a,b,c,multiplicities,H)==(289,65,66,13,51,68,(2,36,250),77)
    z=F(b*c,n)
    P=lambda t:t*t+(1-b-c)*t+b*c-z
    lo,hi=P(d),P(h)
    lam=(a-b)*(a-c)
    assert (lo,hi,lam)==(11,24,2090) and z==12
    for s in range(isqrt(int(lo*hi))+1):
        det=lo*hi-s*s
        assert det>0
        dirs=[(t,x,y)for t in (lo,hi)
              for x in range(-isqrt(int(lo*t)),isqrt(int(lo*t))+1)
              for y in range(-isqrt(int(hi*t)),isqrt(int(hi*t))+1)
              if (x,y)>(0,0) and hi*x*x+lo*y*y-2*s*x*y==t*det]
        A=list(zip(*[(int(t==lo),int(t==hi),x*x,x*y,y*y)for t,x,y in dirs]))
        assert inconsistent(A,[n-H,H,lam*lo,lam*s,lam*hi])
        print('Rank-two basis dot',s,'antipodal types',len(dirs),'frame equations inconsistent.')
print('All four remaining order-289 spectra are excluded.')
