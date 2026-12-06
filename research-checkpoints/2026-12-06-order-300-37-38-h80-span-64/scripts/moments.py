from functools import cache
from fractions import Fraction as F
from itertools import product
def rank(C):
    typ,D,t,z=C
    return D[0]//2+1 if typ=='A' else len(D)+t-1
def center(C):
    typ,D,t,z=C
    return F(1) if typ=='A' else F(len(D)*t,len(D)+t)
@cache
def moments(C):
    typ,D,t,z=C
    if typ=='A':return {(F(0),F(0)),(F(1),F(1)),(F(D[0]//2+1,4),F(1,2))}
    s=len(D);n=s+t;S=set()
    maxd=4 if n<=16 else 3
    if D[0]%2==0:mind=2
    else:mind=1 if sum(D)-3*z else 3
    for a,b,c in product(range(maxd+1),repeat=3):
        if a+b+c>maxd or a>s or b+c>t or (c and a<mind):continue
        q=F(a+b+c)-F((a-b+c)**2,n)
        if q<=3:S.add((q,F(t*a+s*(b-c),n)))
    return S
@cache
def combine(P):
    if not P:return {(F(0),F(0))}
    return {(a+x,b+y)for a,b in moments(P[0]) for x,y in combine(P[1:]) if a+x<=3}
