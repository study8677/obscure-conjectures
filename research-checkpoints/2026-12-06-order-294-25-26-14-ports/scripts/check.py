from fractions import Fraction as F
opposite=[D for D in range(6,17,2) if 7+2*(26-D)<=42]
assert opposite==[10,12,14,16]
for p in range(1,7):
 ports=14-2*p
 axes=1+p+ports
 extra=12-axes
 if extra>=1: assert ports+2*(extra-1)==6<min(opposite)
 else: assert extra<=0
 print(f'weight 14 attachment pairs {p}: ports {ports}, extra axes <= {extra}')
norm=lambda r:F(r)-F(r*r,16)
assert [r for r in range(1,16) if norm(r)<=3 and r not in (4,12)]==[1,2,3,13,14,15]
assert norm(4)==norm(12)==3 and 3-norm(3)==3-norm(13)==F(9,16)<F(2,3)
print('weight 15: selections 1,2,3,13,14,15; 3 and 13 cannot select outside highs')
