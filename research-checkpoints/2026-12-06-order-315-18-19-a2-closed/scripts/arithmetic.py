from fractions import Fraction as F
from math import isqrt
n,d,h,a,b,c,H=315,18,19,2,15,21,222
L=n-H
assert c*H*L//n//H==6
assert n==b*c
def P(z): return z*z+z-(b+c)*z+b*c-1
assert [P(d),P(h)]==[8,10]
assert [c-h,c-d]==[2,3]
assert [(1+isqrt(P(x)*P(y))+(x+y-b-c),1+isqrt(P(x)*P(y))) for x,y in ((h,h),(h,d),(d,d))]==[(13,11),(10,9),(9,9)]
assert h*(h-a)==323
# Sum over all neighbors of p_x dot p_y is (h-a) P(h).
# Summed codegrees equal twice the triangles.
assert (h-a)*P(h)+h+(2*h-b-c)*h==227
