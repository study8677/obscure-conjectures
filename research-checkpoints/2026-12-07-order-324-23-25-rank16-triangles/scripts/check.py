"""Independent finite arithmetic checks for the triangle bound."""
from math import comb
def balanced(n, s):
    q, r = divmod(s, n)
    return (n-r)*comb(q,2) + r*comb(q+1,2)
for m in (67,68):
    for e in range(21):
        delta = 60+e-m
        if delta >= 12:
            assert e in (19,20) and delta <= 13 and delta-2*5 <= 3
for e in (19,20):
    bounds = [min(balanced(k,s)+balanced(10-k,2*e-s) for s in range(limit))
              for k,limit in ((2,3),(3,6))]
    w = balanced(10,2*e)
    assert min(bounds) > 43+e and w+3*(23-e) > 43+e
    print(e, *bounds, w, w+3*(23-e), 43+e)
