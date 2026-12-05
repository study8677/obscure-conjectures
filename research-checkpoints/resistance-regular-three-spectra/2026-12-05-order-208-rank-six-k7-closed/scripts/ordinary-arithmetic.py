from fractions import Fraction as F
from math import comb
found=[]
K=7;T=199
for a in range(1,19//2+1):
 b=19-a
 if b>20:continue
 assert a<13
 e0=comb(a-1,2)+comb(b-1,2)
 if e0<T-K*15:continue
 found.append((a,b))
 for A in range((b-1)//2+1):
  if A and (b%2==0 or not 13<=b<=18):continue
  e=e0-A
  if e<T-K*15:continue
  if not A:
   row=[r for r in range(1,min(b,16)+1) if r-F(r*r,b+1)<=3]
   small=[r for r in row if r<=b//2]
   large=[r for r in row if r>b//2]
   s=max(small)+a-2
   tmax=0 if not large else min(K,(b-1)*(18-(b-2))//(min(large)-1))
  elif F(19-A,4)>3:
   s=a+1;tmax=16-(b-2)
  else:
   assert (a,b,A) in {(2,17,7),(2,17,8)}
   print(a,b,A,"passed to local Gram search")
   continue
  cap=max(15*t+s*(K-t)+comb(K-t,2) for t in range(tmax+1))
  assert cap<T-e
  print(a,b,A,cap,T-e)
assert found==[(1,18),(2,17),(3,16),(4,15)]
assert 17>16
