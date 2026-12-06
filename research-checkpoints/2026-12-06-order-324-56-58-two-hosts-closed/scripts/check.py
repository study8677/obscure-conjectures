from fractions import Fraction as F
from math import isqrt
n,l,h,a,b,c,H=324,56,58,1,54,60,98
p,q=[d*d+(1-b-c)*d+b*c-(b*c)//n for d in (l,h)]
assert (b*c)%n==0 and (p,q)==(38,40)
g=q-isqrt(p*q)
assert g==2
kmax=a*q//g
assert (kmax,h-kmax)==(20,38)
assert h-kmax+1>36
min_class=h-a*q+1
assert min_class==19 and (min_class+1)//2>3
mixed_dot_max=4+kmax-b*c//n
assert mixed_dot_max==14
assert 2*(q-mixed_dot_max)>a*q
assert 3*(h-kmax)>H and H-2>h
for m in range(38,50):
    assert 2*(19+h-m)>m
    assert F(m,8)>c-l
    assert q-mixed_dot_max+g*(h-m)>a*q
assert h-(38-1)>kmax
B=4-F(p,b-a)-F(c,n)
beta=F(3,39)-F(18,53)-F(5,27)
U=1+F(1,39)-F(q,b-a)-F(c,n)
assert beta<0 and U>0 and 1-F(q,b-a)-F(c,n)>0
assert F(38,39)+beta*beta/U>B
assert 4-F(16,39)>B
assert all((m-4)*(59-m)>(m-1)*(54-m) for m in range(39,50))
print('rank-four low/high diagonals:',p,q)
print('high min internal degree:',h-kmax,'minimum equality-class size:',min_class)
print('two hosts; small host size 39 through 49, no twin or external edges')
print('middle budget:',B,'small mask cost floor:',F(38,39)+beta*beta/U)
print('all masks with 1 through m-4 hits excluded; coactivation ratio contradiction')
print('order-324 degree-56/58 spectrum excluded')
