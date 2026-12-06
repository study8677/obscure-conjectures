from fractions import Fraction as F
for a in (0,1,2):
 m=28-2*a
 t=7*(F(m,4)-5)
 W=14*m+92*t
 e=int(a==2)
 dmax=(2492-84*a-14*m-W/2-112*a-28*e)*F(2,7)
 dmin=dmax-4*a*(12-a)
 s=14+92*t/(20+4*t)
 r=dmin/m
 func=r*r+s*s/7+(r+s)**2/(m-8)
 slope=2*r/m+2*(r+s)/(m*(m-8))
 assert func>dmin and slope>1
 print(f'all-select {a}, D in [{dmin},{dmax}], gap at left {func-dmin}, slope {slope}')
