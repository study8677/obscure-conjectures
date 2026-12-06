from fractions import Fraction as F
assert F(437)-F(92,5)*18>0
assert F(75+27,2)==51
for a in range(7):
 m=32-2*a
 t=6*(F(m,4)-5)
 W=12*m+92*t
 d0=(2544-60*a-6*m-W/2-72*a)/3
 dmin=d0-4*(13*a if a<6 else 51)
 s=12+92*t/(20+4*t)
 r=dmin/m
 lower=r*r+24+F(92,5)*t+(r+s)**2/(m-7)
 slope=2*r/m+2*(r+s)/(m*(m-7))
 assert lower>dmin and (a==0 or slope>1)
 print(f'all-select {a}, D in [{dmin},{d0}], gap {lower-dmin}')
