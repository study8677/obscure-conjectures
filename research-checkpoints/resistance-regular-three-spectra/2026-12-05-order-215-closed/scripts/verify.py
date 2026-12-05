from fractions import Fraction as F
from math import comb,isqrt
n,lo,hi=215,46,48
a,b,c=2,43,50
m0,m1,m2=3,42,169
h=186
assert 1+m0+m1+m2==n
assert h*hi+(n-h)*lo==a*m0+b*m1+c*m2
assert h*hi*(hi+1)+(n-h)*lo*(lo+1)==a*a*m0+b*b*m1+c*c*m2
z=F(b*c,n)
B=lambda d:d*d+d-(b+c)*d+b*c-z
bh,bl=B(hi),B(lo)
assert (bh,bl,z)==(28,24,10)
mixed_shift=hi+lo-b-c+z
high_shift=2*hi-b-c+z
cap_cross=mixed_shift+isqrt(int(bh*bl))
cap_edge=high_shift+bh
cap_non=z+bh
assert (cap_cross,cap_edge,cap_non)==(36,41,38)
assert hi-(a*bh//(bh-isqrt(int(bh*bl))))==30
d=hi
cubic=(a+b+c)*(d*d+d)-(a*b+a*c+b*c)*d+a*b*c*(1-F(1,n))
assert d**3+3*d*d-cubic==1912
print("k, required high triangles, maximum if both base weights >=16")
for k in range(19):
    t=956-k
    high_min=t-cap_cross*k
    bound=max(comb(x-1,2)+comb(50-k-x-1,2)+x-1
              for x in range(16,(50-k)//2+1))
    assert bound<high_min
    print(k,high_min,bound)
large_cap=max(cap_edge+2,cap_non+2)
positive_large=(c-0>7)+(c-a>7)*m0
assert 16-1>7 and positive_large==4
assert large_cap*positive_large==172<h
print("Large hosts: <=4 of weight <=43, covering <=172 of 186 highs.")
