"""Independent finite arithmetic fixtures; not an order-192 graph search."""
from itertools import product
from random import Random

ternary=[]
for lo in range(193):
    for hi in range(193-lo):
        zero=192-lo-hi
        if -lo+hi==0:
            m=lo+hi
            assert m%2==0 and m<=192
            assert lo==hi==m//2 and zero==192-m
            ternary.append((lo,zero,hi))
assert len(ternary)==97

unit=[]
for a in range(193):
    for b in range(193-a):
        c=2*a+b
        z=192-a-b-c
        if z>=0 and 4*a+b+c==240:
            assert 16<=a<=40 and (b,c,z)==(120-3*a,120-a,3*a-48)
            unit.append((a,b,c,z))
assert [a for a,*_ in unit]==list(range(16,41))

rand=Random(19284)
feasible=0
for _ in range(1000):
    lo=[rand.randrange(12,22) for _ in range(5)]
    hi=[x+rand.randrange(6) for x in lo]
    witnesses=[x for x in product(*(range(a,b+1) for a,b in zip(lo,hi))) if sum(x)==84]
    assert bool(witnesses)==(sum(lo)<=84<=sum(hi))
    if witnesses:
        feasible+=1
        for k in range(5):
            l=max(lo[k],84-(sum(hi)-hi[k]))
            u=min(hi[k],84-(sum(lo)-lo[k]))
            assert {x[k] for x in witnesses}==set(range(l,u+1))
print(f'{len(ternary)} ternary patterns; {len(unit)} unit patterns; '
      f'1,000 capacity fixtures ({feasible} feasible).')
