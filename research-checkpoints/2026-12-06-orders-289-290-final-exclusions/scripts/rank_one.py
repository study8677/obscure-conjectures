n,d,h,s,t,H=290,97,109,205,10440,116
A,B=(n*(x*x+(1-s)*x+t)-t for x in (d,h))
assert (A,B)==(n*5**2,n*7**2)
assert B>t and H>2
assert H*7%5
print('A B H remainder',A,B,H,H*7%5)
