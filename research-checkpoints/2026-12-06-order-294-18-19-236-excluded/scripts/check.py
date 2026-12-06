from fractions import Fraction as F
from math import comb
from wedge import run
R=(294,18,19,(3,14,21),(11,61,221),236)
n,d,h,(a,b,c),r,H=R
z=F(b*c,n);D=lambda x:x*x+(1-b-c)*x+b*c-z
W=max(k for k in range(d+1)if (k-(d+h-b-c+z))**2<=D(d)*D(h))
E=int(D(h)+2*h-b-c+z);N=int(D(h)+z)
assert (W,E,N)==(9,12,9)
assert a*D(h)/(D(h)+d+h-b-c+z-W)==12
assert (a+b+c)*(h*h+h)-(a*b+a*c+b*c)*h+a*b*c*(1-F(1,n))==h**3+3*h*h-204
A={(x,y)for x in range(1,15)for y in range(x,15)
   if x+y in (17,19,21)}
for x,y in A:
 k=21-x-y
 if comb(x-1,2)+comb(y-1,2)+x-1+k*W<102-F(k,2):continue
 assert (x<=8 or x>11) and (y<=8 or y>11)
assert not run(R,A,True)
print('No ordinary or attached high with mixed degree 0, 2 or 4.')
assert H>36
import components
lo=F(4*H)+F(6*H,28)
hi=F(c*H*(n-H),n)
assert lo>hi
print('Mixed cut lower bound',lo,'above upper bound',hi)
print('Order 294, degree 18/19, 236 highs excluded.')
