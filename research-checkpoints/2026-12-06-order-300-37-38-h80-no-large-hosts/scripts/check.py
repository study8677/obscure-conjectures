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

# Host 30: 30 identical high vectors, mixed weighted support at most 220.
assert 30*18**2 + F((30*54)**2,220) > 816*18
# Host 28: the weighted sum W, mean correction D and transverse term.
n,k,L=28,10,3
T=n*k
mu_min=F(16)+F(2,n); mu_max=F(16)+F(23,n)
assert 16 < mu_min <= mu_max < 17
# On [16,17] the parabola mu*(816-28*mu) is decreasing.
assert 816-2*n*16 < 0
budget=16*(816-n*16)
assert 3*T*budget < 2224**2
# For c_i=<p_i,pbar>/mu, range length <=21/(28*mu).
# Popoviciu variance bound gives the square bound on the parallel correction.
D2=T*(F(21,2*n*16)**2)*3*budget
assert D2 < 53**2
# Total squared transverse norms of p_i, repeated ten times.
B=k*n*(18-mu_min)
assert B==540
# For W<=2224 use a positive RHS and square:
# (3344-W)^2 + B*W^2/(T*17) - B*T*12 is decreasing there.
R=3344; W=2224
assert R>W and (1+B/F(T*17))*W<R
assert (R-W)**2+B*W**2/F(T*17)>B*T*12
assert R+53<28*122
print("Host 28 mixed pairing sum: upper < 3397, lower >= 3416.")
print("Hosts 28, 29 and 30 are impossible; every high has mixed degree >= 12.")
print("The 220 low vectors span the rank-five least-positive projector.")
