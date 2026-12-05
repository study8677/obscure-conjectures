from fractions import Fraction as F
from math import comb
for k in (13,15,17):
 m=28-k
 pairs=[(a,m+2-a) for a in range(1,(m+2)//2+1)
        if comb(a-1,2)+comb(m+1-a,2)>={13:63,15:43,17:27}[k]]
 assert all(b>=8 and a<8 for a,b in pairs)
 assert [(a,b) for a,b in pairs if b<10]==({13:[],15:[],17:[(4,9),(5,8)]}[k])
 print(k,"ordinary candidate weights",pairs)
for a,b in ((5,8),(4,9)):
 e=comb(a-1,2)+comb(b-1,2); cmin=2*(230-e)-255
 bcap=(b-1)*(19-(b-2)); miss=17*(a-1)-(cmin-bcap)
 opts=[(x,y,y+a-x,x+y-2) for x in range(1,a+1) for y in range(1,b+1)
       if (q:=y+a-x)-F(q*q,13)<=3]
 L=[(x,y,s) for x,y,q,s in opts if q<=4]
 H=[(x,y,s) for x,y,q,s in opts if q>=9]
 assert len(opts)==len(L)+len(H)
 if b==8:
  assert (cmin,bcap,miss)==(151,91,8)
  assert all(x<a for x,y,s in H)
  cmax=max(s for x,y,s in H)*miss+max(s for x,y,s in L)*(17-miss)
  assert cmax==143<cmin
  print(a,b,"maximum mask total",cmax,"required",cmin)
 else:
  assert (cmin,bcap,miss)==(143,96,4)
  tmin=min(t for t in range(18) if t*max(s for x,y,s in H)+(17-t)*max(s for x,y,s in L)>=cmin)
  assert tmin==9 and tmin-miss>=2
  assert [(x,y) for x,y,s in H if x==a]==[(4,9)]
  norm=9-F(9*9,13)
  assert 2*norm-3>1
  print(a,b,"identical large projections required",tmin-miss,"at most one")
