from math import comb
from functools import lru_cache
@lru_cache(None)
def W(n,x):
 if not n:return 0 if not x else 100000
 q,r=divmod(x,n);return (n-r)*comb(q,2)+r*comb(q+1,2)
@lru_cache(None)
def LL(K,d1,d2,o):
 mx=-1000000
 for X in range(d1*d2+1):
  both=[]
  for d,s in [(d1,d2),(d2,d1)]:
   z=-100000
   for E in range(comb(d,2)+1):
    cap=(K-7)*comb(d,2)+3*E-W(d,2*E)-W(s,X)
    if cap<0:continue
    lo,hi=0,d*o
    while lo<hi:
     m=(lo+hi+1)//2
     if W(o,m)<=cap:lo=m
     else:hi=m-1
    z=max(z,E+lo)
   both.append(z)
  mx=max(mx,sum(both)+X+comb(o,2))
 return mx
for H,K,B in [(33,14,678),(37,18,902)]:
 N=H-12;T=(B+12)//2
 rr=[]
 for b in range(0,9 if H==33 else 5):
  for e in range((0 if b>=5 else 3)+1):
   for f in range(2):
    if (N-b-e-f)%2:continue
    t=(N-b-e-f)//2
    for i in (0,1):
     for j in (0,1):
      if not i+j<=b<=6+i+j:continue
      x=t+i;y=t+j;o=N-x-y
      if o<0:continue
      upper=36+6*N+4*(b-i-j)+2*e+LL(K,x,y,o)
      rr.append((upper-T,b,e,f,i,j,upper,N,x,y,o))
 if H==37:
    assert max(row[6] for row in rr)==454
 else:
    cases={(b,e,f,i+j) for gap,b,e,f,i,j,*_ in rr if gap>=0}
    assert cases=={(8,0,1,2),(6,0,1,0),(7,0,0,1),(4,3,0,0)}
 print(f"{H=} upper={max(row[6] for row in rr)} possible_cases={sorted({(b,e,f,i+j) for gap,b,e,f,i,j,*_ in rr if gap>=0})}")

# C's upper bounds, B-count elimination, and final b=8 gap.
assert 135+40+15*(7-3)+comb(7,2)<257
assert 135+40+15*(11-3)+comb(11,2)<355
for b,p in [(5,5),(6,5),(7,4),(8,3)]:
    assert 95+120+13*b+17+(14-b)*(6-b+p)<352
assert 78+153+48+5*14<351
assert all(78+153+48+8*d+4*(14-d)<351 for d in range(1,4))
assert all(78+153+48+8*d+(8-d)*(14-d)<351 for d in (5,6))
assert 78+153+48+8*4+4*(14-4)==351
assert 36+6*21+4*6+comb(21,2)-56<345
