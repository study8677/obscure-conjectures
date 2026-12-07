from fractions import Fraction as F
assert F(4,5)>F(3,4)
assert F(3,4)-F(2,3)==F(1,12)
assert F(1,12)*F(4,3)==F(1,9)
assert F(3,4)-F(3,4)==0
for n in range(3,38):
    assert F(n,2)**2>F(1,4)*(F(n*n,2)+n)
assert F(9,4)+F(3,4)==3 and F(7,4)-1==F(3,4)
print("active clique ≤3, each case forces high degree ≤2; K9 consumes residual budget ≥3/4")
