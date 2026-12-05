from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb

b=16
k=13
e=comb(b-1,2)
T=232
small=[]
large=[]
for r in range(1,17):
    if F(r)-F(r*r,17)<=3:
        (small if r<=b//2 else large).append(r-1)
assert small==[0,1,2] and large==[13,14,15]
incidence_cap=(b-1)*(19-(b-2))
max_large=incidence_cap//min(large)
upper=max(15*j+2*(k-j)+comb(k-j,2) for j in range(max_large+1))
assert max_large==5 and upper==119 and T-e==127 and upper<T-e
print("K16:", max_large, "large lows at most,", upper, "mixed triangles at most,", T-e, "needed")
parts=[p for p in combinations_with_replacement(range(10,16),5) if sum(p)==68]
assert 4*15<68 and parts
print("Generalized-line host weight partitions:")
for part in parts:
    print(*part)
