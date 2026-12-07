#!/usr/bin/env python3
"""Independent arithmetic replay of the odd rank-12 component bound."""
from itertools import combinations_with_replacement
from math import comb

pairs = [(48-q,q) for q in range(29) if (48-q)%2==0 and 2*(48-q)+q<=72]
assert pairs == [(24,24),(22,26),(20,28)]
for e,q in pairs:
    assert q-21 >= 3
    assert (96-q)-63 >= 5
    cap = (72-(96-q))//2
    assert cap == (q-24)//2
    print(f"{e=} {q=} {cap=} low_neighbors={36-e} slots={28-e}")
    assert (36-e<=2*(28-e)) == (e==20)
count=0
maximum=0
for c in combinations_with_replacement(range(8),8):
    if sum(c)!=16:
        continue
    s=sum(x*x for x in c)
    high_high=sum(comb(7-x,2) for x in c)
    mixed=2*sum(x*(7-x) for x in c)
    low_low=8+2*comb(8,2)+2*sum(comb(x,2) for x in c)
    assert 2*high_high==128+s
    assert mixed==224-2*s
    assert low_low==48+s
    total=high_high+mixed+low_low
    assert total<=336<(684+20)//2
    maximum=max(maximum,total)
    count+=1
assert count and maximum==320
print(f"degree_multisets={count} max_upper={maximum} required={(684+20)//2}")
