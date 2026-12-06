from fractions import Fraction as F
for a in (0,1):
 m=24-2*a
 b=8-4*a
 W=2*8*m+92*b
 Dmax=F(2240-112*a-24*m-F(W,2)-160*a,4)
 Dmin=Dmax-36*a
 t=16+F(92*b,20+4*b)
 r=Dmin/m
 lower=r*r+t*t/8+(r+t)**2/(m-9)
 assert lower>Dmax
 print(f'all-select lows {a}: trace(A²) <= {Dmax}, exact lower bound {lower}')
