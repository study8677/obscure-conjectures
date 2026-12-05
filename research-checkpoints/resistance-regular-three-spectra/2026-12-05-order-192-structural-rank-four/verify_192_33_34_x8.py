from fractions import Fraction as Q
from math import comb
n,x,y,z=192,8,24,36
for d,e,a in [(33,34,417),(34,34,672)]:
 m3=(x+y+z)*d*(d+1)-(x*y+x*z+y*z)*d+x*y*z-Q(x*y*z,n)
 assert d*(e-1)-(m3-d*(d+1)**2)==a
assert 36+12<64 and 39+12<63 and 48+12==60
assert 2+4*Q(1,4)<12
assert max(2*comb(17,2)+17,0)==289<336
assert all(comb(a-1,2)+comb(b-1,2)+min(a-1,b-1)<=256
           for a,b in [(16,18),(17,17)])
assert 256+2*32+1<335
assert [(a,36-a) for a in range(1,36) if comb(a-1,2)+comb(35-a,2)==336]==[(10,26),(26,10)]
for a,b in [(8,26),(9,25),(10,24)]:
 assert comb(a-1,2)+comb(b-1,2)+(10-a)*(a-1)+(26-b)*(b-1)+1>335
assert 10*26>188
print('PASS: exact parity, common-neighbor and triangle fixtures.')
