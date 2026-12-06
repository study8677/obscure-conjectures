from fractions import Fraction as F
H,p,d=18,9,10
n=2*d
assert H==2*p and n==4*(19-(H-4))
assert H-2-2==H-4
single=d*14-42
dots=F(H*single,p)
mixed_edge_offset,mixed_nonedge_offset=4,2
common=8
constant=2*common-mixed_edge_offset-mixed_nonedge_offset
trace=2*dots-constant*n
assert trace==192
bound=trace/n
assert bound>2
square=bound**2+4*p+(bound+2*p)**2/(n-p-1)
assert square>trace
print(f'active lows {n}, trace(A^2) {trace}, lambda >= {bound}')
print(f'trace lower bound {square} > {trace}')
from math import comb
assert all(F(r)-F(r*r,18)>3 for r in range(4,15))
one_low_max=16+9*2
one_low_min=452-17*10-2*comb(16,2)
assert one_low_max < one_low_min
print(f'17-clique one-low triangle budget {one_low_max} < {one_low_min}')
