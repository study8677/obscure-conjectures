from fractions import Fraction as F
from math import comb
assert all(F(r)-F(r*r,17)>3 for r in range(4,14))
norm=[14+b*b-F((14-b)**2,18) for b in range(2)]
assert all(x>3 for x in norm)
lo=452-17*10-2*comb(15,2)
hi=16+9*3
assert hi<lo
print('unselected-port squared norm lower bounds:',*(str(x) for x in norm))
print(f'one-low triangle budget: {hi} < {lo}')
