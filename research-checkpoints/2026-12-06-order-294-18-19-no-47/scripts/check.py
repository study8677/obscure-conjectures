from pathlib import Path
from math import gcd
from fractions import Fraction as F
from collections import Counter
import gzip,json
from cases import cases
import system,strong
C=cases()
assert len(C)==257 and Counter(len(J)for J,L in C)=={4:18,6:239}
def verify(A,b,R,M,d):
 assert len({i for i,y in d})==len(d)
 assert all(type(i) is int and type(y) is int and 0<=i<len(b) and (i<R or y>=0)for i,y in d)
 t=sum(b[i]*y for i,y in d)
 assert t<0 and all(sum(A[i][k]*y for i,y in d)>=0 for k in range(M))
 return t
seen=set()
for f in sorted(Path('certificates').glob('basic-*.jsonl.gz')):
 with gzip.open(f,'rt') as g:
  for l in g:
   i,d=json.loads(l)
   assert type(i) is int and 0<=i<len(C) and i not in seen
   A,b,R,M=system.system(*C[i],{i for i,y in d})
   verify(A,b,R,M,d);seen.add(i)
assert len(seen)==253
print('Basic component dual certificates:',len(seen))
i,d=json.loads(Path('certificates/strong.json').read_text())
assert i not in seen
A,b,R,M,_=strong.system(*C[i],{i for i,y in d})
print('Equality-enhanced case:',i,'rhs',verify(A,b,R,M,d));seen.add(i)
for p in json.loads(Path('certificates/psd.json').read_text()):
 i=p['i'];d=p['dual']
 assert i not in seen
 J,L=C[i]
 A,b,R,M,_=strong.system(J,L,{i for i,y in d})
 small,edges,_,_,B,D=strong.patterns(J,L)
 u,v=len(J),len(small)
 for h,*w in p['directions']:
    assert h in (-1,1)and len(w)==B and all(type(x) is int for x in w)
    s=sum(w[:u])-sum(w[u:]);f=v*sum(w[:u])+u*sum(w[u:])
    q=B*B*sum(x*x for x in w)-B*s*s
    hi=B*B*sum((w[i]+w[u+j])**2 for i,j in edges)
    row=[]
    for x in sorted(D):
        eta,z,m=D[x]
        big=[m>>i&1 for i in range(u)]
        z0=sum(o*t for o,t in zip(big+list(z),w))
        row.append(h*14*(B*z0-s*(sum(big)-sum(z)))**2)
    rhs=252*q+3*f*f-14*hi if h==1 else -98*q-14*f*f+14*hi
    g=gcd(*row,rhs)
    A.append([x//g for x in row]);b.append(rhs//g)
 print('Covariance case:',i,'rhs',verify(A,b,R,M,d));seen.add(i)
assert len(seen)==len(C)
assert F(81,17)-6<0 and F(16,17)<1
assert 2*8+8*6==64<68
print('257 small components excluded; large-component bound 64 < 68.')
print('No pure ordinary (4,7) mark survives in the degree-18/19 row.')
