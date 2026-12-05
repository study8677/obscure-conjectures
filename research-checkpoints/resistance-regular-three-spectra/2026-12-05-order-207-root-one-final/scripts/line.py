from fractions import Fraction as F
from math import comb
def pairs(k):
 s=23-k;t=(323-k)//2
 return [(a,s-a) for a in range(1,s//2+1)
         if comb(a-1,2)+comb(s-a-1,2)+a-1>=t-14*k]
assert pairs(5)==[(1,17),(2,16),(3,15)]
assert pairs(7)==[(1,15),(2,14),(3,13),(4,12)]
# The apparent fourth pair at k=7 has no crossing (small weight 4).
assert comb(3,2)+comb(11,2)==58<158-7*14
assert 159-120>16+10
assert all(159-(105-a)>45+2*a for a in range(8))
assert 159-92>42+10+10
assert 158-91>42+21
assert 13-(7-3)+7>13
assert 2*(13-(1+7-3))+7>13
assert F(23*134*73,207)==F(9782,9)<9*134
print('Generalized-line and global mixed-edge budgets verified')
assert 14+6*7+comb(6,2)==71 <158-(comb(14,2)-7)
