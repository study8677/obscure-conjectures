from fractions import Fraction as F
from math import ceil,comb
def opts(last,lo_norm=6,high=273,pmax=7,rmax=75,top=36):
 above=top-9
 def push(t,r,m,p,q):
    if m>=r and m<=high:yield(t,r,m,p,q)
 for t,c in [(6,F(4,3)),(7,F(3,2)),(8,F(2))]:
    for p in range(1,pmax+1):
      yield from push('E',t,min(t*(t+1)//2,(9*t+above*p)//2),p,c)
 for r in range(3,37):
  for p in range(1,pmax+1):
   h=max(0,r-11)
   missing=max(ceil(F(max(0,r-p)*h,2)),ceil(F(r*max(0,r-p-1)*h,2*(r-2))))
   N=min(comb(r,2)-missing,(9*r+above*p)//2,9*r)
   if p==1:N=min(N,max(5*(r-1),(9*r+min(11,r))//2))
   yield from push('O',r,N,p,F(r,4))
 for r in range(2,4*lo_norm+1):
  for k in range(1,r):
   v=r-k
   for a in range(1,v+1):
    if a==1 and r>4*lo_norm-3:continue
    for p in range(1,pmax+1):
      m=min(a*(v-a)+2*k,(9*r+above*p)//2)
      if a==1:m=min(m,36)
      yield from push('P',r,m,p,F(a))
 for v in range(2,last+1):
  for a in range(1,v//2+1):
   b=v-a;r=v-1;c=F(a*b,v)
   for p in range(1,pmax+1):
    def cap(n,d):
      d=min(d,35)
      return max(k*d+(n-k)*min(d,8 if k==p else 9) for k in range(min(p,n)+1))
    m=min(cap(a,b),cap(b,a),high,(9*r+above*p)//2)
    if a>=10 and p<a:
      m=min(m,a*b-ceil(F((b-1)*(a-9)+(a-p)*(b-9),2)))
    yield from push('B',r,m,p,c)

assert (6*2+68*27+249*36-30*324)//4==273
assert all(((22-2*d)**2-22)//2==-9 for d in (10,12))
assert 1+F(comb(22,2),9)<28
A,B,C=F(17),F(137,10),F(3,10)
O=set(opts(35))
assert len(O)==15451
assert all(m<=A*q+B*p+C*r for t,r,m,p,q in O)
assert 9*A+7*B+75*C==F(1357,5)<273
print('15,451 component envelopes satisfy the cost-mode-rank inequality.')
print('273 > 1357/5: an ordinary bipartite nonstar base on >=36 sites is necessary.')
