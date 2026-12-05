from fractions import Fraction as F
from math import comb
hi,lo=28,27
n=210;a,b,c=5,21,30
J=F(b*c,n)
P=lambda d:d*d+d-(b+c)*d+b*c-J
W=(a+b+c)*(hi*hi+hi)-(a*b+a*c+b*c)*hi+a*b*c-F(a*b*c,n)
S=hi**3+3*hi*hi-W
assert (P(hi),P(lo),J,S)==(11,6,3,477)

def convex(x,m):
 q,r=divmod(x,m)
 return m*comb(q,2)+q*r
for k in (1,3,5,7,9,11):
 m=hi-k; T=(S-k)//2; low_edges=15
 e_min=T-low_edges*k
 if k in (9,11):
  poss=[(c,l) for c in range(16*k+1) for l in range(comb(k,2)+1)
        if c+2*l<=15*k and convex(c,m)+convex(2*l,k)<=8*comb(k,2)+3*l]
  need={9:126,11:149}[k]
  assert max(c+l for c,l in poss)==need
  e_min=T-need
 ordinary=[]
 assert m>14
 for aj in range(1,(m+2)//2+1):
  bj=m+2-aj
  if bj>21:continue
  E=comb(aj-1,2)+comb(bj-1,2)
  if E<e_min:continue
  assert aj<13
  ordinary.append((aj,bj))
  star_counts=[r for r in range(1,min(bj,16)+1) if r-F(r*r,bj+1)<=3]
  big=[r for r in star_counts if r>bj//2]
  small=max(r for r in star_counts if r<=bj//2)+aj-2
  tmax=0 if not big else min(k,(bj-1)*(19-(bj-2))//(min(big)-1))
  bound=max(t*15+(k-t)*small+comb(k-t,2) for t in range(tmax+1))
  if bound>=T-E:
   assert (k,aj,bj,E)==(11,5,14,84)
   Ns=[(c,l) for c,l in poss if c+l==T-E]
   assert Ns==[(133,16)]
   big_cap=(bj-1)*(19-(bj-2))
   small_missing=k*(aj-1)-(133-big_cap)
   assert small_missing==2
   assert 5*(bj-1)+(k-5)*(small-(aj-1))<133-k*(aj-1)
   overlap=2*(min(big)-1)-(bj-1)+(aj-1)-small_missing+1
   assert overlap==10>9
   assert (min(big)-1)+(aj-1)-small_missing+5>15
   print(k,aj,bj,0,"at least six large form a low clique but exceed mixed cap")
  else:print(k,aj,bj,0,bound,T-E)
  if bj%2==0 or not 13<=bj<=16:continue
  for A in range(1,(bj-1)//2+1):
   if E-A<e_min:continue
   half=F(m+2-A,4)<=3
   b0=14-(bj-2)
   assert b0>=0
   if half:
    assert (k,aj,bj,A,b0)==(11,4,15,7,1)
    cmax=b0*15+(k-b0)*(m-A)
    bound=(cmax+15*k)//2
   else:bound=max(t*15+(k-t)*(aj+1)+comb(k-t,2) for t in range(min(k,b0)+1))
   assert bound<T-E+A
   print(k,aj,bj,A,bound,T-E+A)
 print(k,"ordinary candidate weights",ordinary)
