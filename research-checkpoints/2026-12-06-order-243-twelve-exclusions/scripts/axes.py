from fractions import Fraction as F
from math import isqrt
n,d,h,a,b,c,H=243,23,24,3,18,27,159
L=n-H;z=F(b*c,n)
norm=lambda x:x*x+(1-b-c)*x+b*c-z
S=(b-a)*(c-a)
assert (norm(d),norm(h),z,S,L)==(1,4,2,360,84)
# Fully opposite highs must be adjacent: otherwise their codegree is z-4.
# Each such adjacency uses 8 of the 12 total deficit.
assert z-4<0 and a*norm(h)//8==1
# If both low axes present, highs are all axial. An axis with >2 highs
# is single-sign and balances at most floor(84/2) of them.
assert (H+1)//2>2 and 2*((H+1)//2)>L
# One low axis. Remaining height squares are zero, three, or four.
assert 4-1==3 and isqrt(12)**2!=12
# Mixing height 2 and sqrt(3) violates integrality of a high pair.
assert S%4==0 and S//4>2  # height-2-only: y signs balance, impossible
assert S%3==0
J=S//3;ax=H-J
assert (J,ax)==(120,39) and J%2==0
# The two vertical sign populations are equal; antipodal types forbid
# a mixture of the two horizontal signs at these counts.
for A in range(J//2+1):
    C=J//2-A
    for B in range(J//2+1):
        D=J//2-B
        if A and D and max(A,D)>1 or B and C and max(B,C)>1:continue
        assert A+B in (0,J)
# Orient the obliques positively in x. Axial highs have one sign and
# must be negative, since otherwise the low population cannot balance.
assert ax>2 and J+2*ax>L and abs(J-2*ax)<=L
choices=[(x,y) for x in range(h+1) for y in range(h+1) if 3*x+2*y==a]
assert choices==[(1,0)]
assert J>ax*((2*a)//3)
print('Oblique highs need',J,'axial incidences; axial capacity',ax*((2*a)//3))
