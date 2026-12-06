from fractions import Fraction as F
from itertools import product
assert all(F(r)-F(r*r,16)>3 for r in range(5,12))
min_norm=min(r+b*b+c*c-F((r-b-c)**2,18) for r in range(12,15) for b,c in product((0,1),repeat=2))
assert min_norm>3
high_dot=1+10-5
mixed_sum=140-42+2*(14-high_dot)
small=3+2+9-4
big=16-4
coactivation=(6+20-14)//2
assert 6*big+4*small<mixed_sum and coactivation==6
print(f'missed-port norm {min_norm}>3; massive neighbors >=7, coactivation <=6')
assert all(F(r)-F(r*r,18)>3 for r in range(12,15))
for M in range(11):
 outside_pairs=21-M
 sum_outside_dot=2-10+outside_pairs
 required=140-42+28-sum_outside_dot
 available=12*M+10*(10-M)
 assert required==113+M and required>available
print('one degree-three port would require at least 13 massive lows but has only ten lows')
