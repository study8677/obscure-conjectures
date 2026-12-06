from fractions import Fraction as F
assert 37*F(76,3)-22*(23-F(29,3))-18*F(70,3)-36==188
assert 37*F(76,3)-22*(23-F(29,3))-16*F(70,3)-32-2*(1+16-F(23,3))>=188
D=lambda r:72-24*r+r*r
assert [r for r in range(24) if D(r)>=0]==[0,1,2,3,21,22,23]
assert [D(r) for r in (21,22,23)]==[9,28,49]
def entries(r,t):
 return {(o,e,24*e-24*o+r*t) for e in (0,1) for o in range(max(0,r+t-23),min(r,t)+1) if (24*e-24*o+r*t)**2<=D(r)*D(t)}
assert entries(21,21)=={(19,1,9)}
assert entries(21,22)=={(20,1,6)}
assert entries(21,23)=={(21,1,3),(21,0,-21)}
for r in (2,3):assert all(o==r for o,e,v in entries(21,r))
assert [(o,e,v) for o,e,v in entries(21,1) if not o]==[(0,0,21)]
assert 400>28*(4+F(24,3))
assert 529>49*(1+F(48,5))
assert F(8,3)>2+F(12,24)
assert 484>49*(4+F(24,5))
assert 80**2>49*64
assert 9*(23-3)<188
print("Host excess, mask norms, and population comparisons verified.")
