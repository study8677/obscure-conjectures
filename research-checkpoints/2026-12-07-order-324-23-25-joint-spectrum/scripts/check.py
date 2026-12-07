"""Recompute the profile contradiction using exact rational arithmetic."""
from fractions import Fraction as F
m,n=81,140
c,d=F(9*9,9+9),F(8*20,8+20)
x,y=F(23)+F(m,81)-m/c,F(23)+F(n,81)-n/d
z=F(m*n,81**2)
assert x >= 0 and y >= 0
assert x*y-z == -F(29,81)
print(x,y,z,x*y-z)
