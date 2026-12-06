from fractions import Fraction as F
from math import comb
n,d,h,a,b,c=270,12,13,2,9,15
z=F(b*c,n)
D=lambda d:d*d+d-(b+c)*d+b*c-z
off=d+h-b-c+z
E=int(D(h)+2*h-b-c+z)
N=int(D(h)+z)
W=max(w for w in range(d) if (w-off)**2<=D(h)*D(d))
delta=D(h)+off-W
cap=a*D(h)//delta
T0=(h**3+3*h*h-((a+b+c)*(h*h+h)-(a*b+a*c+b*c)*h+a*b*c*(1-F(1,n))))/2
assert (E,N,W,cap,T0)==(7,5,4,4,41)
for k in (0,2,4):
 m=h-k
 assert m>N
 for A in range(1,(m+2)//2+1):
  B=m+2-A
  if B>9:continue
  high=comb(A-1,2)+comb(B-1,2)
  if high+k*W < T0-k//2:continue
  assert (k,A,B)==(4,2,9)
  share_room=E-(B-2)
  assert share_room==0
  # Each low neighboring x can meet at most the one high on the small side.
  bound=high+k+comb(k,2)
  assert bound<T0-k//2
  print('remaining mode',k,A,B,'triangle cap',bound,'target',int(T0-k//2))
print('ordinary mark impossible in all modes')
