import json
from itertools import combinations
from pathlib import Path
from system import system
J=(12,16,16,16)
C=[]
for a in range(13):
 for b in range(a,13):
  c=12-a-b
  if c<b:continue
  R0=[16-x for x in (a,b,c)]
  L=[(3,a),(5,b),(9,c)]
  for i,j in combinations(range(3),2):
   k=3-i-j
   r=R0[i]+R0[j]-R0[k]
   assert r%2==0
   if r<0:break
   L.append(((2<<i)+(2<<j),r//2))
  else:
   C.append(((a,b,c),tuple(sorted((m,n)for m,n in L if n))))
assert len(C)==19
R=[]
for line in Path('certificates/dual.jsonl').read_text().splitlines():
 ix,a,b,c,d=json.loads(line)
 assert type(ix) is int and 0<=ix<len(C) and ix not in R
 (u,v,w),L=C[ix];assert (u,v,w)==(a,b,c)
 A,B,n,m=system(J,L,{i for i,y in d})
 assert len({i for i,y in d})==len(d)
 assert all(type(i) is int and type(y) is int and 0<=i<len(B) and (i<n or y>=0)for i,y in d)
 val=sum(B[i]*y for i,y in d)
 assert val<0
 assert all(sum(A[i][k]*y for i,y in d)>=0 for k in range(m))
 print((a,b,c),'patterns',m,'exact dual RHS',val)
 R.append(ix)
assert len(R)==18
S=[C[i]for i in range(len(C))if i not in R]
assert S==[((0,0,12),((6,14),(9,12),(10,2),(12,2)))]
print('Remaining local shape:',S[0])

# Spectrally separated survivor, using integer host directions w.
from math import gcd
from system import patterns
J=(12,16,16,16)
L=S[0][1]
p=json.loads(Path('certificates/psd-four-certificate.json').read_text())
A,b,R,M=system(J,L,{i for i,y in p['dual']})
small,edges,_,_,B,D=patterns(J,L)
u,v=len(J),len(small)
for h,*w in p['directions']:
    assert h in (-1,1) and len(w)==B and all(type(x) is int for x in w)
    s=sum(w[:u])-sum(w[u:])
    f=v*sum(w[:u])+u*sum(w[u:])
    q=B*B*sum(x*x for x in w)-B*s*s
    hi=B*B*sum((w[i]+w[u+j])**2 for i,j in edges)
    row=[]
    for x in sorted(D):
        eta,z,m=D[x]
        big=[m>>i&1 for i in range(u)]
        a=sum(big); n=sum(z)
        zw=sum(o*t for o,t in zip(big+list(z),w))
        row.append(h*2*(B*zw-s*(a-n))**2)
    rhs=64*q+f*f-2*hi if h==1 else -16*q-7*f*f+2*hi
    g=gcd(*row,rhs)
    A.append([x//g for x in row]);b.append(rhs//g)
d=p['dual']
assert len({i for i,y in d})==len(d)
assert all(type(i) is int and type(y) is int and 0<=i<len(b) and (i<R or y>=0)for i,y in d)
val=sum(b[i]*y for i,y in d)
assert val<0
assert all(sum(A[i][k]*y for i,y in d)>=0 for k in range(M))
print('Final case: spectral covariance directions',len(p['directions']),'dual RHS',val)
print('No four-big component around degree 12 survives.')
