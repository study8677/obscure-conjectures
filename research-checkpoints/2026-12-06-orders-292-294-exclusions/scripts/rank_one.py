from fractions import Fraction as F
n,d,h,s,t,H=294,46,47,82,1617,28
a,b,c=12,33,49
A,B=[n*(x*x+(1-s)*x+t)-t for x in (d,h)]
assert (A,B)==(21**2,63**2)
assert B>t and H>a
P,N=91,175
assert H+P+N==n and 3*H+P-N==0
x,y,z=325,-200,52
assert H*x+P*y+N*z==0 and 3*H*x+P*y-N*z==0
den=H*x*x+P*y*y+N*z*z
const=(a*N//2)*(y-z)**2+(3*a*H//2)*(x-y)**2
linear=(x-z)**2-2*(y-z)**2-2*(x-y)**2
assert linear<0 and F(const,den)<b
print('Rayleigh intercept',F(const,den),'increment',F(linear,den),'necessary lower bound',b)
