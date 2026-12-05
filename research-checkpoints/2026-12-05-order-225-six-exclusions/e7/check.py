from math import comb
from fractions import Fraction as F
z=F(8,5)
D=F(32,5);DL=F(7,5)
E=int(D+44-39+z);N=int(D+z);offset=21+22-39+z
W=max(j for j in range(21) if (j-offset)**2<=D*DL)
delta=D+offset-W
assert (E,N,W,delta,5*D)==(13,8,8,4,32)
for k in (0,2,4,6,8):
 m=22-k;T=127-k//2
 assert m>N
 c=0
 for A in range(1,(m+2)//2+1):
  B=m+2-A
  if B>max(E,N)+2:continue
  if comb(A-1,2)+comb(B-1,2)+A-1<T-k*W:continue
  if (A-1)*max(0,E-k-(A-1))>5*D-k*delta:continue
  if A==1 and B>N+2 and T>comb(m,2)+m*min(k,E-(B-2))+comb(k,2):continue
  c+=1
 assert c==0
 print(k,'no ordinary or attached mode')
assert 89>36
possible=set()
for row in open('certificates/e7-directions.txt'):
 v=list(map(int,row.split()))
 assert v[0]==7 and len(v)==9+2*v[8]
 for j in range(9,len(v),2):possible.add(sum(v[j:j+2]))
assert possible=={24,27}
assert all(n%3==0 for n in possible) and 89%3!=0
print('E7 component sizes',sorted(possible),'cannot sum to 89')
