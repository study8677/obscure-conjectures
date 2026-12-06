from fractions import Fraction as F
n,d,h,a,b,c,H=256,21,22,4,16,24,12
z=F(b*c,n)
def D(q): return q*q+q-(b+c)*q+b*c-z
off=d+h-b-c+z
W=max(w for w in range(d) if (w-off)**2<=D(d)*D(h))
delta=D(h)+off-W
lower=h-H+1
upper=a*D(h)//delta
T0=F(h**3+3*h*h-((a+b+c)*(h*h+h)-(a*b+a*c+b*c)*h+a*b*c*(1-F(1,n))),2)
assert (lower,upper,T0,h-d)==(11,11,137,1)
allowed=[k for k in range(lower,upper+1) if (T0-F(k,2)).denominator==1]
assert not allowed
print('mixed degree bounds', lower,upper)
print('required triangles at k=11:',T0-F(11,2))
