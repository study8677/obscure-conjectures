from fractions import Fraction
from math import comb
def binom(n,k):
    return comb(n,k) if 0<=k<=n else 0

def kraw(j,d):
    return sum((-1)**s*binom(d,s)*binom(12-d,j-s) for s in range(j+1))

def main():
    rows=tuple(tuple(kraw(j,d) for d in (0,4,6)) for j in (2,3))
    assert rows==((66,2,-6),(220,-12,0))
    assert 4*13-8==44
    bound=1+Fraction(220,12)+Fraction(66+2*Fraction(220,12),6)
    assert bound==Fraction(328,9) and bound<37
    print('Delsarte rows',rows,'; code bound',bound,'versus minimum 44')
    for s in range(1,16):
        for t in range(1,16):
            x,y=Fraction(t,s+t),Fraction(s,s+t)
            assert x+y==1 and s*x==t*y
            assert s*x*x+t*y*y==Fraction(s*t,s+t)
    print('225 exact bipartite projection identities checked')
if __name__=='__main__':
    main()
