from fractions import Fraction as F
assert 2*81-154==8 and 154-81==73
assert max(9*k+7*(9-k) for k in range(5))<73
for q in range(4,14):
    assert q-F(q*q,18)>3
assert F(65,7)-9==F(2,7)<F(1,2)
assert 3*F(2,7)<1 and (3-F(49,18))*F(2,7)<F(1,4)
assert 630-2*154==322<342==2*171
print("two nine-by-nine bases would require both 322 and 342 marks")
assert 18+17*8==154 and F(3)+F(4*4,36)<4
assert F(10,9)*F(2,7)<1
assert 18*35-2*154==322
print("one eighteen-by-eighteen base has the same mark contradiction")
