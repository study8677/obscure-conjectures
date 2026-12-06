from pathlib import Path
from fractions import Fraction as F
from math import gcd
from cases import cases
from strong import system,patterns
import json
assert 10*(5+2)<72
assert 18*64+12*36+18*8+12*6>198*8
assert 9+9*4<60
assert F(72,8+6)>5 and F(72,8+7)<=5
assert 8*3>18
assert 10*4<60
C=cases();assert len(C)==7
print('Large components: no (5,6), and no weight-eight component with a degree-three host.')
D=json.loads(Path('certificates/dual.json').read_text())
assert sorted(p['i']for p in D)==[0,2,3,4,5,6]
for p in sorted(D,key=lambda p:p['i']):
 i=p['i'];d=p['dual'];J,L=C[i]
 A,b,R,M,_=system(J,L,{j for j,y in d})
 S,edges,_,_,B,V=patterns(J,L)
 u=len(J);v=len(S)
 for h,*w in p['directions']:
    assert h in (-1,1) and len(w)==B and all(type(x) is int for x in w)
    s=sum(w[:u])-sum(w[u:])
    f=v*sum(w[:u])+u*sum(w[u:])
    q=B*B*sum(x*x for x in w)-B*s*s
    hi=B*B*sum((w[i]+w[u+j])**2 for i,j in edges)
    row=[]
    for x in sorted(V):
        eta,z,m=V[x]
        big=[m>>i&1 for i in range(u)]
        z0=sum(o*t for o,t in zip(big+list(z),w))
        row.append(h*14*(B*z0-s*(sum(big)-sum(z)))**2)
    rhs=252*q+3*f*f-14*hi if h==1 else -98*q-14*f*f+14*hi
    g=gcd(*row,rhs)
    A.append([x//g for x in row]);b.append(rhs//g)
 assert len({j for j,y in d})==len(d)
 assert all(type(j) is int and type(y) is int and 0<=j<len(b) and (j<R or y>=0)for j,y in d)
 value=sum(b[j]*y for j,y in d)
 assert value<0 and all(sum(A[j][k]*y for j,y in d)>=0 for k in range(M))
 print('Small base',i,J,L,'patterns',M,'exact RHS',value)
print('Only the pure ordinary K1,8 base survives.')
