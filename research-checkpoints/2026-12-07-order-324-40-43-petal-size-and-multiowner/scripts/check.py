from fractions import Fraction as F
from itertools import product
from math import comb
def C(n,k):return comb(n,k) if 0<=k<=n else 0
def K(n,j,d):return sum((-1)**i*C(d,i)*C(n-d,j-i) for i in range(j+1))
def check(entries,diag,cap,M):
    assert max(entries)==-cap
    assert 1+F(diag,cap)<M
    print(diag,-cap)
def pairs(n):
    for d,g in product(range(n+1),range(2)):
        u=F(124*g-31*(17-2*d)-5,88)
        if abs(u)<=1: yield d,u
def first(d,u):return 4*K(16,2,d)+u*(7*K(16,1,d)+7*K(16,15,d)+6*K(16,16,d))
assert first(0,F(1))==710
check([first(d,u) for d,u in pairs(16)],710,F(2232,88),29)
def all_private(d,u):return 31*(K(16,2,d)+K(16,16,d))+(88*u-26)*K(16,1,d)
assert all_private(0,F(1))==4743
check([all_private(d,u) for d,u in pairs(16)],4743,217,28)
def one_leaf(d,f,u):
    w=1-2*f
    return (u*w+(3*u-1+w)*K(15,1,d)+K(15,2,d)+u*(1+w)*K(15,15,d))
assert one_leaf(0,0,F(1))==153
check([one_leaf(j-f,f,u) for j,u in pairs(16) for f in range(2) if 0<=j-f<=15],
      153,F(131,22),28)
rows=[
 (15,[(2,5),(12,1)],[(1,20)],[],663,25),
 (16,[(2,11),(12,2)],[(1,36)],[(14,8)],1695,65),
 (17,[(2,1)],[(1,3),(15,3)],[],153,7),
 (18,[(2,1),(16,1)],[(1,2)],[],153,7),
 (19,[(2,1),(16,1)],[],[],153,7)]
for r,B,L,Q,diag,cap in rows:
    def form(d,u):return sum(w*K(r-2,j,d) for j,w in B)+u*sum(w*K(r-2,j,d) for j,w in L)+u*u*sum(w*K(r-2,j,d) for j,w in Q)
    vals=[form(d,F(4*g-r+2*d,20-r)) for d,g in product(range(r-1),range(2)) if abs(4*g-r+2*d)<=20-r]
    assert form(0,F(1))==diag
    check(vals,diag,cap,28)
check([K(18,2,8),K(18,2,10)],153,7,28)
print('Owner side one has order <= 30; two distinct owners force rank <= 14.')
