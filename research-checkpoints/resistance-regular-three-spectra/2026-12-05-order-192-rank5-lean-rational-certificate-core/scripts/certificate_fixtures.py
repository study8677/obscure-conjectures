"""Independent integer checks of mixed-sign weighted certificate fixtures."""
from random import Random
from fractions import Fraction

rng=Random(192240)
def check(a,b,y,eq):
    if any(w<0 and not e for w,e in zip(y,eq,strict=True)):
        return False
    combo=[sum(row[j]*w for row,w in zip(a,y,strict=True)) for j in range(len(a[0]))]
    return all(c>=0 for c in combo) and sum(u*w for u,w in zip(b,y,strict=True))<0

for i in range(1000):
    eqrow=[rng.randrange(-10,11) for _ in range(5)]
    eqb=rng.randrange(-20,21)
    y=rng.choice([-3,-2,-1,1,2,3])
    offset=[rng.randrange(8) for _ in eqrow]
    ineq=[-y*c+r for c,r in zip(eqrow,offset,strict=True)]
    delta=rng.randrange(1,5)
    b=[eqb,-y*eqb-delta,rng.randrange(30)]
    A=[eqrow,ineq,[rng.randrange(-9,10) for _ in eqrow]]
    assert check(A,b,[y,1,0],[True,False,False])
    assert not check(A,[b[0],b[1]+delta,b[2]],[y,1,0],[True,False,False])
    assert not check(A,b,[y,-1,0],[True,False,False])
    x=[Fraction(rng.randrange(30),rng.randrange(1,10)) for _ in eqrow]
    first=sum(u*v for u,v in zip(eqrow,x,strict=True))
    second=sum(u*v for u,v in zip(ineq,x,strict=True))
    assert y*first+second==sum(u*v for u,v in zip(offset,x,strict=True))>=0
    assert not (first==eqb and second<=b[1])
print("1,000 valid integer certificates; 2,000 rejected variants; 1,000 exact rational evaluation checks.")
