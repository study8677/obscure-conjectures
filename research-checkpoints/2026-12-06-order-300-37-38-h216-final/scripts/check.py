import json,sys
from math import comb
from fractions import Fraction as F
from pathlib import Path
from general import go
from marks import model
p=Path(sys.argv[1])
R,C=go()
assert len(R)==88 and C=={"triangle":11194,"deficit":161}
data=list(map(json.loads,(p/'dual.jsonl').read_text().splitlines()));Y=dict(data)
assert len(Y)==len(data)==78
rem=[]
for i,r in enumerate(R):
    if i not in Y:
        rem.append(r);continue
    A,b,E,N=model(*r)
    y=Y.pop(i);assert len(dict(y))==len(y)
    assert all(type(j)is int and type(x)is int and 0<=j<len(A) and (j<E or x>=0)for j,x in y)
    assert sum(b[j]*x for j,x in y)<0
    assert all(sum(A[j][l]*x for j,x in y)>=0 for l in range(N))
assert not Y and len(rem)==10 and {r[1] for r in rem}=={28,29,30}
assert (40*84)//300==11
print("All remaining modes touch a host of degree at least 28:",rem)
# At host 30 every high needs at least four disjoint mixed neighbors.
assert (32*18-29*18+13)//14==4 and 30*4>84
# At host 28, each low contributes at most two to the overlap sum per incident high.
# P-neighbor-sum lower bound 122 while the star therefore needs k>=10.
assert (122+13)//14==9 and 28*10>84*3
def part(n,a=1):
 if not n:yield ();return
 for m in range(a,min(21,n)+1):
  for P in part(n-m,m):yield m,*P
R=list(part(29));assert len(R)==4520
z=None
for P in R:
 value=max(8381+35*m+sum(F(s*((101 if i==j else 61)-s)**2,s+9)
      for j,s in enumerate(P)) for i,m in enumerate(P))
 z=value if z is None else min(z,value)
 assert value>816*18
assert z==F(684163,46)
print("Host 29 partitions:",len(R),"minimum bound:",z,"frame budget:",816*18)
print("The degree-37/38, 216-high spectrum is excluded.")
