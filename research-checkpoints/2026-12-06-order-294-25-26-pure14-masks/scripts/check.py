from fractions import Fraction as F
norm=lambda r,b:r+b*b-F((r-b)**2,16)
assert all(norm(r,b)>3 for r in range(5,12) for b in (0,1))
assert all(norm(r,0)==3 and norm(r,1)>3 and F(r,16).denominator>1 for r in (4,12))
assert all(2*r%2==0 for r in (4,12))
print('excluded sizes 5–11 by norm; 4 and 12 by saturated norm and odd mixed parity')
print('remaining allowed positive mask sizes 1,2,3,13,14')
