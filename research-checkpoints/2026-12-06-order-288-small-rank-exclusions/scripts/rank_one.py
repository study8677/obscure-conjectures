n,d,h,b,c,H=288,73,74,64,78,184
s,t=b+c,b*c
A,B=(n*(x*x+(1-s)*x+t)-t for x in (d,h))
assert (A,B)==(192*4**2,192*5**2)
assert (t-B)%n==192 and H*5>(n-H)*4
print('A B same-tier remainder high total low maximum',A,B,(t-B)%n,H*5,(n-H)*4)
