from fractions import Fraction as F
for n,D,p in [(5,20,(12,-18,7)),(6,27,(63,-90,32)),(7,35,(40,-55,18))]:
    assert D==n*(n+3)//2
    assert tuple(F(n+3)*x for x in (n+1,-n-4,F(4)-F(4,n+3))) == tuple(F((n+3)*(n+1),p[0])*v for v in p)
    a,b,c=p
    print(n,D,b*b-4*a*c)
assert (18*18-4*12*7)<0
assert 12*12<145<13*13
assert F(21,16)<F(3,2)
assert (63*F(2,3)**2-90*F(2,3)+32)==0
assert (63*F(16,21)**2-90*F(16,21)+32)==0
