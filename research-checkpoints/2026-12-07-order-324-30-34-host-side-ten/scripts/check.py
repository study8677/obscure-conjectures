from fractions import Fraction as F
from math import ceil
rows=[]
for t in range(11,19):
 for s in range(max(t,36-t),77-t):
    v=s+t;C=F(s*t,v);D=9-C
    if D<0:continue
    for p in range(1,8):
        def cap(a,b):
            b=min(b,35)
            return max(k*b+(a-k)*min(b,8 if k==p else 9)
                       for k in range(min(a,p)+1))
        U=min(273,cap(s,t),cap(t,s),(9*(v-1)+27*p)//2,
                          s*t-ceil(F((s-1)*(t-9)+(t-p)*(s-9),2)))
        for n in range(v-1,U+1):
            j=273-n
            if max(F(j,9 if p==7 else 36),F(1,2) if j else 0)<=D:
                 rows.append((s,t,p,n))
print('rows',len(rows),'s,t',sorted({(s,t)for s,t,p,n in rows}))
assert len(rows)==36
for s,t,p,N in rows:
 v=s+t;D=9-F(s*t,v)
 assert v>=45
 assert 6*v//(v-7)<=7
 assert N>3*(s-1)+t
 assert min(4*s-3*t,3*s)>v
 assert (F(min(4*s-3*t,3*s),v)-1)**2>D*(1+F(25,v))
 assert (1-F(7,v))*(9*s+27*t-2*N)>168-2*N+9*v
print('all closed')
