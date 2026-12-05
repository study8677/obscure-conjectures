import itertools

def sign(a):
    return (a>0)-(a<0)

def sign_surd(a,b,D):
    # Exact sign of a+b*sqrt(D).
    if a==0:return sign(b)
    if b==0 or sign(a)==sign(b):return sign(a)
    return sign(a*a-b*b*D)*sign(a)

# Path P4 has 0, 2, 2-sqrt(2), 2+sqrt(2). The graph is NOT a candidate
# for the theorem; it is solely a fixture for the exact projector formula.
# For its lower irrational root, j=2, beta=2+sqrt(2), n=4.
for degree in (1,2):
    X=4*(degree*degree+degree-2*degree)
    Y=3*2-4*degree
    # Numerator times n = X+Y beta.
    num=sign_surd(X+2*Y,Y,2)
    shift=-1   # sign(alpha-j)
    gap=-1     # sign(alpha-beta)
    assert num==1 and num*shift*gap==1 and num*shift<0
    assert not (num*shift>0)
    assert num*shift<0  # the old rejection condition fires incorrectly

checks=0
for nn,shift,gap in itertools.product(range(-20,21),range(-8,9),range(-10,0)):
    assert (nn*shift*gap>=0)==(nn*shift<=0)
    checks+=1
assert checks==6970
print(f'{checks} integer sign cases and two exact P4 projector diagonal fixtures')
