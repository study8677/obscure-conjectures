from fractions import Fraction as F
from math import comb
# m>20 is ruled out by the single-low projection norm.
assert F(1,2)+F(22,8)>3 and F(1,2)+F(20,8)==3
p=11; H=2*p; m=H-2; k=14
U=comb(m,2)-(p-1)
for f in range(7):
    N=2*k-2*f
    dist=F(p*N*N,4)
    E=F(6*comb(N,2)-dist,2)
    if E.denominator!=1 or E<0:
        print(f,"double lows; impossible single-edge count",E); continue
    R=(k-f)*(p-1)+f*m
    required=H*(447-U-R)
    cap=7*E+f*H*5
    assert cap<required
    print(f,'double lows; upper',cap,'required',required)
