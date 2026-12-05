from math import comb
from fractions import Fraction as F
n,lo,hi=216,21,22
a,b,c=2,18,24
q=F(b*c,n)
B=lambda d:d*d+d-(b+c)*d+b*c-q
assert (B(lo),B(hi),q)==(10,12,2)
M=(a+b+c)*(hi*hi+hi)-(a*b+a*c+b*c)*hi+a*b*c*(1-F(1,n))
assert hi**3+3*hi*hi-M==328
assert int(F(c*152*64,n))==1080 < 152*8
for k in (0,2,4,6):
 m=hi-k; T=164-k//2
 assert m>14
 C=[]
 for x in range(1,(m+2)//2+1):
  y=m+2-x
  if y>18:continue
  e=comb(x-1,2)+comb(y-1,2)+x-1
  if T-13*k>e:continue
  if (x-1)*max(0,16-k-(x-1))>24-2*k:continue
  C.append((x,y))
  assert y>16 or y==16
  cmax=(y-1)*max(0,16-(y-2))+(x-1)*k
  assert e+cmax+comb(k,2)<T
 print(k,m,T-13*k,C)
print("If all k>=8: 1216 mixed edges > 1080 upper bound.")
