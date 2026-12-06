from fractions import Fraction as F
from math import gcd,isqrt
n,l,h,a,b,c,H=325,71,72,5,65,74,1
g=gcd(n,b*c);q=n//g;v=b*c//g
A,B=[(n*(d*d+(1-b-c)*d+b*c)-b*c)//g for d in (l,h)]
top=isqrt(A*B)
p=top-(top+v)%q
assert (g,q,v,A,B,p)==(65,5,74,191,216,201)
assert h*(B-p)==a*B and h*p==(h-a)*B
u=F(p*p,B)
t=A-u
allowed=[j for j in range(-A,A+1) if (j+v)%q==0 and abs(j-u)<=t]
assert allowed==[186,191]
e=F(186)-u
assert (t,e)==(F(95,24),F(-25,24))
assert t-e==5 and all(t+(k-1)*e>0 for k in (1,2,3))
print('unique high: all 72 neighbor products equal',p)
print('centered residual diagonal',t,'distinct residual pairing',e)
print('the Gram is positive definite for one, two or three distinct residuals')
print('order-325 degree-71/72 spectrum excluded')
