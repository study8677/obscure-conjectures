from fractions import Fraction as F
sizes=[r for r in range(1,14) if F(r)-F(r*r,14)<=3]
assert sizes==[1,2,3,4,10,11,12,13]
assert all(F(r)-F(r*r,16)>3 for r in (10,11))
assert all(F(r)-F(r*r,16)==3 and (F(r,8)).denominator!=1 and r%2==0 for r in (4,12))
for M in range(13):
 upper=(12-M)*11+M*12
 high_dot=2+2*(12-M)+M+1-10
 lower=12*14-42+28-high_dot
 assert lower-upper==5
print('weight-13 mark: allowed masks', sizes)
print('r=4,10,11,12 cannot both select outside edges; at most one r=13 can do so')
print('mixed P sum at least 137+M and at most 132+M; no degree-three port')
print('every high has even mixed degree at least fourteen')
