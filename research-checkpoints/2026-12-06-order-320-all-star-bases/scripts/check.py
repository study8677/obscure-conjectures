from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb,isqrt

def study(H,h,c,a,b,degs,rholeast):
    C=F(320,c)
    off=F(b*c,320)
    hp=h*h+h-(b+c)*h+b*c-off
    lp=(h-1)**2+h-1-(b+c)*(h-1)+b*c-off
    mixed=max(v for v in range(321) if (v-off)**2<=hp*lp)-off
    md=hp-mixed
    rosters=[]
    for m in range(2,H//min(degs)+1):
      for ds in combinations_with_replacement(degs,m):
        E=sum(ds)
        if E%2 or E>H or max(ds)>E//2:continue
        t=E//2;n=m+t
        rosters.append(ds)
        C0=F(m*t,n)
        assert C0<C
        # Axes can only have binary x and y in {-1,0,1} by geometric argument.
        for u in range(m):
         for f in range(t-min(degs)+1):
          if f and u<2:continue
          z=u+f
          if z>=4:
           assert z-F(z*z,n)>3
          if u==3 and f==0:
           assert 3-F(9,n)+(1-F(3*t,n))**2/(C-C0)>3
        if h==50:
            assert t-2*comb(m,2)>=2 and 2*min(degs)-4>=28
        else:
            assert m in (2,4)
            if m==4:
                assert 3-F(9,n)+(1-F(2*t-m,n))**2/(C-C0)>3
    results=[]
    for u,v in combinations_with_replacement(degs,2):
     for z in range(rholeast,c-1-v):
        J=b+c-2*h-off
        Pij=z+J
        # Shifted integer pairings to the two highs have sum s-2*off for integer s.
        cap=max(s-2*off for s in range(1,321) if (s-2*off)**2<=lp*(2*hp+2*Pij))
        total=a*hp*2-2*(hp-Pij)-md*(2*(c-2)-u-v)
        margin=z*(2*mixed-cap)-total
        assert margin>0
        results.append(margin)
    print(f'{h-1}/{h}: {len(rosters)} degree-size envelopes; {len(results)} common-low cases; strict margin >= {min(results)}')

study(84,50,52,8,40,range(16,23,2),10)
study(108,58,60,4,52,range(21,38,2),6)
print('no degree-two smaller part in either spectrum')

for h in (50,58):
    C=F(320,52) if h==50 else F(16,3)
    size=[(3,t) for t in range(21,70)]+[(4,t) for t in range(28,85)] if h==50 else [(3,t) for t in range(36,109)]
    dmin=15 if h==50 else 34
    for m,t in size:
        N=m+t
        assert all(z-F(z*z,N)>3 for z in range(4,N-dmin))
        if m==4:
            assert 3-F(9,N)+(1-F(3*t,N))**2/(C-F(m*t,N))>3
    if h==50:
        lp,baseline,off,base,rmax=F(31,2),F(111,2),F(39,2),F(-21,2),28
        assert 2*21-4>28 and 3*21+2*15>84 and 3*21+15>84-15
    else:
        lp,baseline,off,base,rmax=F(129,4),F(399,4),F(117,4),F(129,4),21
        assert 2*34-4>44 and 3*34>108-11 and 3*34+12>108
    gaps=[]
    for r in range(rmax+1):
     for s in range(4):
        norm=base+6*r+2*s
        if norm<0:continue
        cap=max(F(i)-off for i in range(401) if (F(i)-off)**2<=lp*norm)
        gap=r*(baseline-cap)-(-48+6*r+2*s)
        assert gap>0
        gaps.append(gap)
    print(f'{h-1}/{h}: degree-three local cases {len(gaps)}, strict minimum {min(gaps)}')
assert 2*23<84<6*15
print('only star bases in both rows; exactly four odd stars for 49/50')
