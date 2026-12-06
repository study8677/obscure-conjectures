from fractions import Fraction as F
n,d,h,a,b,c,H=247,21,24,1,19,26,9
z=F(b*c,n)
def D(x): return x*x+x-(b+c)*x+b*c-z
off=d+h-b-c+z
maximum=max(w for w in range(d) if (w-off)**2<=D(d)*D(h))
gap=D(h)+off-maximum
assert (D(d),D(h),maximum,gap)==(9,12,12,2)
upper=a*D(h)//gap
lower=h-H+1
assert lower>upper
print('247 high mixed degree: at least',lower,'and at most',upper)
