from fractions import Fraction as F
from math import comb
delta=F(1,38)
def K(n,r,d):
 C=lambda x,k:comb(x,k) if 0<=k<=x else 0
 return sum((-1)**a*C(d,a)*C(n-d,r-a) for a in range(r+1))
for j,rs,dist in [(10,(2,8),[3,4,5,6]),(11,(2,),[4,6])]:
 n=j-1;diag=F(j,4)+delta
 assert [d for d in range(n+1) if any(abs(F(e)-diag+F(d,2))<=3-diag for e in (0,1))]==dist
 top=sum(K(n,r,0) for r in rs)
 off=max(sum(K(n,r,d)for r in rs)for d in dist)
 assert (top,off)==(45,-3) and 1-top/off==16
 print(f'axes {j}: distances {dist}; half-low count at most 16')
keep=[]
for J in (12,14,16):
 k=30-J;cap=16-J
 assert 2*k-2*cap==28
 for p in range(J-10,J//2+1):
  j=J+1-p
  state='excluded' if j>=10 else 'open'
  print(f'host {J}; opposite pairs {p}; axes {j}: {state}')
  if state=='open':keep.append((J,p))
assert keep==[(12,4),(12,5),(12,6),(14,6),(14,7),(16,8)]
