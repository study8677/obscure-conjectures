from fractions import Fraction as F
n,d,h,a,b,c,H=270,24,25,5,18,27,2
z=F(b*c,n);D=lambda x:x*x+x-(b+c)*x+b*c-z
off=d+h-b-c+z
W=max(w for w in range(d) if (w-off)**2<=D(d)*D(h))
delta=D(h)+off-W
lower=h-H+1;upper=a*D(h)//delta
assert (lower,upper)==(24,15)
print('degree-24/25: at least',lower,'and at most',upper,'mixed neighbors at each high')
