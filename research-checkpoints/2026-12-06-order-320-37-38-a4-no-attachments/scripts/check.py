from fractions import Fraction as F
from math import comb
for j,allowed in [
    (8,[1,2,3,4,5,6]),(9,[2,3,4,5,6]),(10,[3,4,5,6]),(11,[4,6])
]:
    a=F(j,4)+F(1,28)
    assert [d for d in range(1,j) if any(abs(e-a+F(d,2))<=3-a for e in (0,1))]==allowed
a=F(8,4)+F(1,28)
assert [e for e in (0,1) if abs(e-a+F(1,2))<=3-a]==[1]
assert [e for e in (0,1) if abs(e-a+F(5,2))<=3-a]==[0]
for j,degree in [(10,(2,8)),(11,(2,))]:
    n=j-1
    def k(r,x):
        return sum((-1)**i*comb(x,i)*comb(n-x,r-i) for i in range(r+1) if i<=x and r-i<=n-x)
    dist=[3,4,5,6] if j==10 else [4,6]
    assert sum(k(r,0) for r in degree)==45
    assert all(sum(k(r,x) for r in degree)==-3 for x in dist)
for J in (12,14,16):
    for M in range(24,37,2):
        I=40-J-M//2
        K=320-J-I-M
        alpha=F(M,4)-6
        q=22-alpha
        W=2*(34*22-(J-2)*q)-68*alpha
        x=19*I
        assert I>0 and K>0
        assert 19-2*(W-2*x)/M-(J*q+W-x)/K<0
        E=J*q*q+361*I+(W-2*x)**2/M+(J*q+W-x)**2/K
        assert E>1008*q
    print(J,'every even M through 36 excluded by projector moments')
assert F(896,22)<42 and F(26*38-896,4)==23
assert 40-24<=16 and 38-24==14 and 26*40-896==144
assert 2*40+6*14==164<28*38-896
assert F(24*256,176)==F(384,11)<38
print('balanced sign words contradict M>=38 at weights 14 and 16')
print('no attached ordinary component')
