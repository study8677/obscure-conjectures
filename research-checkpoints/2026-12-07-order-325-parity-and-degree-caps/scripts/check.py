from fractions import Fraction as F
from math import comb
for l,H,x,y,M in [(32,33,5,26,35),(36,37,5,30,39)]:
 p=x*y*M
 C=lambda D:D**3+2*D*D+l*D-(x+y+M)*(D*D+D)+(x*y+x*M+y*M)*D-p+p//325
 low,hi=C(l),C(H)
 assert (low,hi)==((488,678) if H==33 else (684,902))
 s0,uni,end=(17,21,25) if H==33 else (21,25,29)
 for s in range(s0,end+1,2):
    t=(hi+s-1)//2
    k=H+1-s
    u=4 if s==s0 else 1 if s<=uni else 0
    assert comb(s-1,2)+2*k+comb(k,2)+u*(s-3)<t
    assert 5*(s-4)>3*(s+1)
    if s==s0:
      assert (s-2)**2>9*(s+2)
 assert F(s0*(1+2*s0),1+3*s0)>F(325,M)
 s=20 if H==33 else 18
 assert F(s*(s+1),2*s+1)>F(325,M)
 print(H,low,hi,18 if H==33 else 16,15 if H==33 else 19)
