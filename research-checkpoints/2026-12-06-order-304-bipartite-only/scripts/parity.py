from fractions import Fraction as F
n,d,h,a,b,c,H=304,35,36,6,28,38,172
z=F(b*c,n)
f=lambda x:x*x+(1-b-c)*x+b*c-z
D,DL=f(h),f(d)
off=d+h-b-c+z
W=max(x for x in range(d) if (x-off)**2<=D*DL)
N=D+z
kcap=int(a*D/(D+off-W))
g=(a+b+c)*(h*h+h)-(a*b+a*c+b*c)*h+a*b*c*(1-F(1,n))
T0=F(h**3+3*h*h-g,2)
ks=[k for k in range(kcap+1) if (T0-F((h-d)*k,2)).denominator==1]
assert ks==list(range(1,24,2)) and h>N and c-d==3
mmin=h-max(ks)
assert mmin==13
assert all((h+2-k)%2==1 for k in ks)
print('global mixed degrees',ks,'minimum high induced degree',mmin)
print('attached weight must be odd; a fully paired component would have even weight')
print('ordinary base degrees across an edge have opposite parity')
