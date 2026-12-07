"""Exact numerical replay, independent of Lean."""
from itertools import combinations as choose, combinations_with_replacement
from math import comb

assert 3*8-3*2 > 15 and 14+2 > 15
assert 15-9 == 6 and 15-10 == 5
rows = []
V = tuple(range(10))
pairs, triples = list(choose(V,2)), list(choose(V,3))
for e in range(17,21):
    best, count = 999, 0
    for d in combinations_with_replacement(V,10):
        if sum(d) != 2*e:
            continue
        W = sum(comb(x,2) for x in d)
        if W > 43+e:
            continue
        count += 1
        arr = [d[i]+d[j] for i,j in pairs]*3
        arr += [sum(d[x] for x in t)-d[y] for y in V for t in triples
                if y not in t and d[y] <= sum(d[x]>0 for x in t)]
        arr += [sum(d[:3])] * comb(e-15,3)
        best = min(best, W+sum(sorted(arr)[:23-e]))
    assert best > 43+e
    rows.append((e,count,best,43+e))
assert rows == [(17,326,63,60),(18,161,68,61),(19,51,75,62),(20,6,80,63)]
for row in rows:
    print(*row)
