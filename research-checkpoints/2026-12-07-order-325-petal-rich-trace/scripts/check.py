from fractions import Fraction as F
from itertools import product
for M,n,d in [(35,27,35),(39,97,125)]:
    assert (M-16-F((M-9)*M,325))/(M-14)==F(n,d)
    for a,b,k in product(range(1,10),range(10),range(1,11)):
        if k<a or a+b+k<5:continue
        assert M*a+2*k+9*b+7*(k-a)==9*(a+b+k)+(M-16)*a
    print(M,F(n,d),2*F(n,d))
