from fractions import Fraction as F
assert 230-(5*35+2*8)==39>36
assert 5*35+2*8>=4*35+3*9
assert F(8,5)-F(17,18)<F(2,3)
assert F(5,6)*2>F(8,5) and 16+2*4<=36
assert 9*F(8,5)<15
assert 230-14==216>6*34+8
assert 216>6*35+5 and 216>5*35+2*9 and 216-8>6*34
assert 230>6*36+5 and 230>7*32
for v in range(42,83):
    assert F(7)*(2-F(10,v))**2>F(11)*(2-F(4,v))
assert (33-9-3)**2>7*6*9
print('With at most five host modes, outside order exceeds 36.')
print('With six host modes or degree 36, seven safe sites violate the frame rank.')
print('The order-324 degree-40/43 spectral row is excluded.')
