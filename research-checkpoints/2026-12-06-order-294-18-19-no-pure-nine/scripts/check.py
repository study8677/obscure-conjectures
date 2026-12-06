from fractions import Fraction as F
from math import gcd
from pathlib import Path
from nine import system,patterns
import json
# The large-component contradiction at a marked (2,9) edge.
assert 4-F(16,17)>3
assert 9+9*3<2*(102-5-28)-10*9
assert 7-(16-9-4)==4 and 7-(16-9-6)==6
# The surviving small case is K_(2,9).
J,L=(9,9),((3,9),)
A,b,R,M=system(J,L)
small,edges,_,_,B,D=patterns(J,L)
u,v=len(J),len(small)
P=json.loads(Path('certificates/dual.json').read_text())
for h,*w in P['directions']:
    assert h in (-1,1)and len(w)==B and all(type(x) is int for x in w)
    s=sum(w[:u])-sum(w[u:])
    f=v*sum(w[:u])+u*sum(w[u:])
    q=B*B*sum(x*x for x in w)-B*s*s
    hi=B*B*sum((w[i]+w[u+j])**2 for i,j in edges)
    row=[]
    for x in sorted(D):
        eta,z,m=D[x]
        big=[m>>i&1 for i in range(u)]
        row.append(h*14*(B*sum(o*t for o,t in zip(big+list(z),w))-s*(sum(big)-sum(z)))**2)
    rhs=252*q+3*f*f-14*hi if h==1 else -98*q-14*f*f+14*hi
    g=gcd(*row,rhs)
    A.append([x//g for x in row]);b.append(rhs//g)
d=P['dual']
assert len({i for i,y in d})==len(d)
assert all(type(i) is int and type(y) is int and 0<=i<len(b) and (i<R or y>=0)for i,y in d)
val=sum(b[i]*y for i,y in d)
assert val<0 and all(sum(A[i][k]*y for i,y in d)>=0 for k in range(M))
print('Large component containing a pure 9-host: triangle upper 36, required 48.')
print('K2,9: patterns',M,'exact dual RHS',val)
print('No weight-9 host survives in an attachment-free component.')
