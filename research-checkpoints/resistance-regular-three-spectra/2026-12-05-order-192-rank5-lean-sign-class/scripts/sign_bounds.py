"""Independent finite replay of the product floor, endpoints and rounding."""
count=ends=0
for low in range(5):
    t=18-low
    base=t-12
    for d in range(base,15):
        n=d*(t+2-d)
        assert n>=14*base
        if n<13*(base+1):
            assert d in (base,14)
            ends+=1
        count+=1
assert (count,ends)==(55,10)
m=0
for n in range(193):
    for low in range(193):
        if 84<=n+13*low:
            assert (max(0,84-n)+12)//13<=low
            m+=1
print(f'{count} degree pairs, {ends} endpoint cases, {m} rounded inequalities.')

from random import Random
g=Random(192600)
for _ in range(1000):
    edges={(x,y) for x in range(14) for y in range(14) if g.randrange(7)==0}
    chosen={y for y in range(14) if g.randrange(2)}
    degree_sum=sum(sum(1 for x,y in edges if y==b) for b in chosen)
    assert degree_sum==len({e for e in edges if e[1] in chosen})<=len(edges)
print("1,000 finite endpoint-count fixtures.")
