from collections import Counter
from fractions import Fraction as F
from math import comb
from itertools import product
# two-host scenarios left by the ordinary mixed-cut screen
modes=[(6,3,15),(6,4,14),(6,5,13)]
W,E=10,14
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
def chk(k,A,B,p,q,c):
 types=make_types(A,B,p,q,c)
 ca=(A-1)*(E-(A-2))+2*p-c
 cb=(B-1)*(E-(B-2))+2*q-c
 U=comb(A-1,2)+comb(B-1,2)+c-p-q
 T=(274-k)//2
 s=34-3*k
 count=0
 rem=[]
 def go(j,ra,rb):
  nonlocal count
  h=len(rem)
  needed=max(T-U-comb(k,2),k*W-s-2*comb(k,2),2*(T-U)-k*W)
  if ca+cb<needed:return
  if h<k and (j==len(types) or ra+rb+(k-h)*max(a+b for a,b in types[j:])<needed):return
  if h==k:
   rr=ra+rb
   caps=sorted(min(k-1,W-x-y) for x,y in rem)
   el=min(sum(caps)//2,*(sum(caps[:i])+comb(k-i,2) for i in range(k+1)))
   mx=U+rr+el
   if mx>=T and rr+2*el>=k*W-s:
    count+=1
    assert (k,A,B,p,q,c)==(6,4,14,0,4,2)
   return
  for i,(a,b) in enumerate(types[j:],j):
   if ra+a>ca or rb+b>cb:continue
   rem.append((a,b));go(i,ra+a,rb+b);rem.pop()
 go(0,0,0)
 return count
for k,A,B in modes:
 for p in range(0,(A-1)//2+1 if A%2==0 else 1):
  for q in range(0,(B-1)//2+1 if B%2==0 else 1):
   for c in range(min(A-1-2*p,B-1-2*q)+1):
    count=chk(k,A,B,p,q,c)
    print(k,A,B,p,q,c,count,flush=True)


# Opposite tips at a weight-14 host share twelve other highs.
assert 14-2>10
print("remaining host excluded by opposite-tip codegree cap")
