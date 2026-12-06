from collections import Counter
from fractions import Fraction as F
from math import comb
from itertools import product
# two-host scenarios left by the ordinary mixed-cut screen
modes=[(12, 1, 23), (12, 2, 22), (14, 1, 21), (14, 2, 20)]
W,E=25,28
def make_types(A,B,p,q,c):
 sa=A-1-2*p-c
 sb=B-1-2*q-c
 out=set()
 for x,y,w,z,ra,rb in product(range(c+1),range(c+1),range(c+1),range(c+1),range(sa+1),range(sb+1)):
  if x+y+w+z!=c:continue
  # common host incidences 00, 01, 10, 11
  if not(p or q or c):
   # u^2+(1-u)^2 and independent singleton costs
   # A singles with bit 1: (1-u)^2, bit 0: u^2; B opposite.
   coeff0=1+sa-ra+rb; coeff1=1+ra+sb-rb
   norm=F(coeff0*coeff1,coeff0+coeff1)
   if norm<=3 and ra+rb<=W:out.add((ra,rb))
   continue
  for u2 in range(3):
   v2=2-u2
   if x+z and u2!=1 or y and u2!=0 or w and u2!=2:continue
   norm=u2*u2+v2*v2+(sa-ra)*u2*u2+ra*v2*v2+(sb-rb)*v2*v2+rb*u2*u2
   # a unique external coordinate for each shared host pair and each aux
   norm+=x*u2*u2+y*u2*u2+w*v2*v2+z*v2*v2
   norm+=(p+q)*(u2==1)
   if norm>12:continue
   ia=ra+w+z+p*u2;ib=rb+y+z+q*v2
   if ia+ib<=W:out.add((ia,ib))
 return sorted(out)
for k,A,B in modes:
 for p in range(0,(A-1)//2+1 if A%2==0 and A<=22 else 1):
  for q in range(0,(B-1)//2+1 if B%2==0 and B<=22 else 1):
   for c in range(min(A-1-2*p,B-1-2*q)+1):
    ts=make_types(A,B,p,q,c)
    print(k,A,B,p,q,c,len(ts),*(v for t in ts for v in t))
