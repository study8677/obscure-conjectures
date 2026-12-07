from fractions import Fraction as F
from math import comb

def b(n,k):
    return comb(n,k) if 0<=k<=n else 0

def K(n,j,d):
    return sum((-1)**i*b(d,i)*b(n-d,j-i) for i in range(j+1))

def f(n,d,w):
    return sum(K(n,j,d)*x for j,x in w)

def main():
    base=((2,1),(8,1),(10,3))
    diagonal=f(10,0,base)
    a=[f(10,d,base) for d in range(3,8)]
    assert diagonal==93 and a==[-3]*5
    print('rank ten: diagonal 93, distinct cap -3, size <=32')
    cases=[
        (9,1,385,15,((2,4),(3,1),(8,1)),((1,12),(2,3),(7,3),(8,12))),
        (5,2,31,1,((2,1),),((1,7),(3,7))),
        (6,2,31,1,((2,1),(4,1)),((1,3),(3,3))),
        (7,2,155,5,((2,5),(4,1)),((1,20),)),
        (8,2,465,15,((2,14),(4,1)),((1,40),)),
    ]
    for r,o,u,v,A,B in cases:
        n=r-o
        def kernel(d,s):
            return f(n,d,A)+s*f(n,d,B)
        assert kernel(0,1)==u
        pts=[(d,F(4*g-r+2*d,12-r)) for d in range(n+1) for g in (0,1)
             if abs(4*g-r+2*d)<=12-r]
        vals=[kernel(d,s) for d,s in pts]
        assert max(vals)==-v
        bounds=1+F(u,v)
        assert bounds<44
        print('rank',r,'owners',o,': pairs',len(pts),'diagonal',u,'distinct cap',-v,'size <=',int(bounds))
if __name__=='__main__':
    main()
