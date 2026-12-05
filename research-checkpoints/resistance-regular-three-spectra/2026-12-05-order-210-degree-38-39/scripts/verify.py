from fractions import Fraction as F
from math import isqrt
n,lo,hi=210,38,39
a,b,c=1,35,42
z=F(b*c,n)
B=lambda d:d*d+d-(b+c)*d+b*c-z
NL,NH=B(lo),B(hi)
L=(a-b)*(a-c)
assert (z,NL,NH,L)==(7,19,20,1394)
assert isqrt(int(NL*NH))==19
size=1+hi-NH
assert size==20
S=(lo**3+3*lo*lo)-((a+b+c)*(lo*lo+lo)-(a*b+a*c+b*c)*lo+a*b*c-F(a*b*c,n))
assert S==931 and S%2==1
def scores(N):
 slack=n*z*N-L*N
 allowed=[x for x in range(-int(z),int(N)+1) if size*(x+z)*(N-x)<=slack]
 return slack,allowed
assert scores(NH)==(1520,[-7,-6,-5,-4,17,18,19,20])
assert scores(NL)==(1444,[-7,-6,-5,-4,16,17,18,19])
assert 2*NH-4*(2*NH-2*17)==16 # high pair lower dot is 8
assert 2*NH-4*(NL+NH-2*16)==12 # high pair lower dot is 6
assert 192*17-18*7>0
res1=NL-F(16*16,NH)
res2=NL-F(4*4,NH)
upper=F(8)+F(16*4,NH)
assert res1*res2<upper**2
max_cross_ip=7
assert 2*(NL-max_cross_ip)>NL
assert n*18<size*(n-size)
print("Low and high quadratic slack ledgers:",scores(NL),scores(NH))
print("Intercluster edges have degree at most 1; cut Rayleigh bound",
      F(n*18,size*(n-size)),"< 1")
print("Degree-38/39 spectrum excluded.")
