import sys,json
from fractions import Fraction as F
from math import comb

def modes(row):
 n,lo,hi,(a,b,c),mult,nh=row
 assert c-hi==2
 z=F(b*c,n)
 D=lambda d:d*d+d-(b+c)*d+b*c-z
 dh,dl=D(hi),D(lo)
 edge=int(dh+2*hi-b-c+z)
 ne=int(dh+z)
 mid=hi+lo-b-c+z
 w=next(x for x in range(hi,-1,-1) if x<=mid or (x-mid)**2<=dh*dl)
 cost=dh+mid-w
 kmax=min(int(a*dh//cost),hi,n-nh) if cost>0 else min(hi,n-nh)
 cubic=(a+b+c)*(hi*hi+hi)-(a*b+a*c+b*c)*hi+a*b*c*(1-F(1,n))
 t0=F(hi**3+3*hi*hi-cubic,2)
 for k in range(kmax+1):
  T=t0-F((hi-lo)*k,2)
  if T.denominator!=1: continue
  m=hi-k
  e=T-k*w
  att=m<=ne and comb(m,2)>=e
  both=[]
  for s in range(1,(m+2)//2+1):
   l=m+2-s
   if l>edge+2 or comb(s-1,2)+comb(l-1,2)+s-1<e:continue
   if (s-1)*max(0,edge-k-(s-1))>a*dh-k*cost:continue
   if s==1 and T-comb(m,2)>m*max(0,edge-(l-2))+comb(k,2):continue
   both.append((s,l))
  e8=m<=28 and e<=m*m//4+2*m
  e7=m<=16 and e<=m*m//4+m
  yield k,m,int(e),att,both,e7,e8

rows=[(221,28,32,(1,26,34),(4,64,152),162),
      (221,30,32,(3,26,34),(4,64,152),107)]
cases=[list(modes(row)) for row in rows]
for row,c in zip(rows,cases):
 print('row',row)
 for x in c: print(*x)
assert all(not (att or pairs or e7 or e8) for _,_,__,att,pairs,e7,e8 in cases[0])
assert all(not e7 for _,_,__,att,pairs,e7,e8 in cases[1])
assert [(k,m) for k,m,_,a,_,__,___ in cases[1] if a]==[(12,20)]
pairs=[(A,B,k) for k,m,_,a,ps,e7,e8 in cases[1] for A,B in ps]
assert pairs==[(2,26,6),(2,25,7),(2,24,8),(1,22,11),(1,21,12)]
for A,B,k in pairs[:3]:
    # Only host weight 22 supports attachments, so each of these
    # large-side neighbors already shares B-2 highs with the mark.
    T=360-k
    e=comb(B-1,2)+comb(A-1,2)+(A-1)
    c=(B-1)*max(0,24-(B-2))+(A-1)*k
    l=comb(k,2)
    assert T>e+c+l
    print('ordinary pure host contradiction',A,B,k,T-e-c-l)
pop=[(j,k) for j in range(108) for k in range(108) if 21*j+22*k==107]
assert pop==[(3,2)]
print('remaining host populations',pop)

# Strong mixed pairs have rank-four Gram product at least 11.
assert 22**2>10*(2*16+2*(12-4))
# All marks in K21 saturate the five common-low limit.
c21=20*5
assert c21==2*(348-comb(20,2))-12*18
I=21*12
Q=I+2*comb(21,2)*5
assert I**2==27*Q and I%27!=0
# In K22 minus t opposite pairs, every ordinary mark
# needs nine strong incidences; every attached mark needs twelve.
for t in range(12):
 if t<11:
  c=4*(21-2*t)+5*(2*t)
  assert 2*(349-(comb(21,2)-t))-c==194
  assert 11*16+2*8<194<=11*16+2*9
 if t:
  c=5*(22-2*t)+6*(2*t-2)
  assert 2*(348-(comb(20,2)-(t-1)))-c==12*18
I=22*9
Q0=2*comb(22,2)*4
assert I*I>19*(I+Q0) and 2*I>19
assert 3*28+2*20>221-107
print('distinct strong-low populations need',3*28+2*20,'but only',221-107,'lows exist')
