from fractions import Fraction as F
n,d,h,a,b,c,H=273,84,87,3,78,91,248
z=F(b*c,n)
D=lambda v:v*v+v-(b+c)*v+b*c-z
assert (z,D(d),D(h))==(26,16,25)
h_modes=[(X,U,V) for X in range(h+1) for U in range(h-X+1) for V in range(h-X-U+1) if 10*X+U+9*V==15]
assert sorted(h_modes)==[(0,6,1),(0,15,0),(1,5,0)]
assert -25+26+(2*h-b-c)==6
assert -25+26==1
# With no opposite high edges, B is the total count of high-to-opposite-low edges;
# parity and the low signed equations give 9 B + 8 E = 2010.
assert (15*H+12*(n-H))//2==2010
assert 10*10>96
B=max(B for B in range(25*9+1) if 9*B<=2010 and (2010-9*B)%8==0)
assert B==218
for m in range(10):
 s=(96-10*m)//9
 p=9*m+8*s-12
 assert m*p<=621-50*(9-m)
upper=25*621-50*(225-B)
lower=min((124+2*r)*(124-2*r) for r in (-3,-1,1,3))
assert upper==15175 and lower==15340 and upper<lower
print('high local modes:',sorted(h_modes))
print('max opposite high-low incidence:',B)
print('opposite-high pairs: required',lower,'capacity',upper)
