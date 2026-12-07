from fractions import Fraction as F
from itertools import combinations
from model import P,model,dot,candidates

tests=[
    ((1,19,20,22,22,23,23),3,
     {0:1,1:9,2:8,3:8,5:9,7:7,9:9,11:9,14:12},
     {(0,0,0,0,1,1):1,(0,0,0,1,0,1):2},
     10,15,F(-119,132),F(21921231,98000),86),
    ((1,20,20,22,22,22,23),2,
     {1:12,2:11,3:11,4:11,6:8,8:10,11:14},
     {(1,0,0,0,-1):1},
     11,11,F(0),F(3085203,6125),98),
]
profiles=set(candidates())
for p,g,base,mom,trace,half,mx,margin,cap in tests:
    assert p in profiles
    A,b,d=model(p)
    shapes=sorted(set(p));n=len(shapes)
    assert P[shapes[g]][6:]==('cp',5,0)
    R=F(25,3)-sum(P[i][2]for i in p)
    assert R<1
    hrow=1+n+2*g
    assert b[hrow]==28*p.count(shapes[g])
    wanted=b[hrow]+60
    b[hrow]=wanted
    dirs=[tuple(int(i==j)for i in range(n+1))for j in range(n+1)]
    dirs.extend(tuple(int(k==i)+s*int(k==j)for k in range(n+1))
                for i,j in combinations(range(n+1),2) for s in (-1,1))
    w=[0]*len(b)
    for i,v in base.items():w[i]=v
    for a,v in mom.items():w[1+3*n+2*dirs.index(a)+1]=v
    w[hrow]=half;w[-1]=trace
    assert half>0 and all(x>=0 for x in w[d:])
    assert max(dot(w,a)for a in A)==mx<=0
    assert dot(w,b)==margin>0
    bound=F(wanted)+(241*mx-margin)/half
    assert bound.numerator//bound.denominator==cap<wanted
    print(p,'outside common cost',R,'pair would require',wanted,'certified cap',cap,'exact margin',margin)
