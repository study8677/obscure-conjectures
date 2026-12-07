"""Exact numerical replay, independent of Lean."""
from itertools import combinations as choose, combinations_with_replacement
from math import comb

assert 3*8-3*2 > 15 and 14+2 > 15
assert 16-9 == 7 and 16-10 == 6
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
        arr += [sum(d[:3])] * comb(e-14,3)
        best = min(best, W+sum(sorted(arr)[:23-e]))
    assert best > 43+e
    rows.append((e,count,best,43+e))
assert rows == [(17,326,63,60),(18,161,68,61),(19,51,75,62),(20,6,80,63)]
for row in rows:
    print(*row)
assert min(18+r-r*s for r in range(4) for s in range(4-r)) == 17
assert 2+12+3+8 == 25 > 23
count, best = 0, 999
for d in combinations_with_replacement(V,10):
    if sum(d) != 32:
        continue
    W = sum(comb(x,2) for x in d)
    if W > 59:
        continue
    count += 1
    dp = [0] + [999]*7
    for i,j in pairs:
        c = d[i]+d[j]
        dp = [min(dp[k-r] + r*c + (3 if r == 3 else 0)
                  for r in range(min(3,k)+1)) for k in range(8)]
    best = min(best, W+dp[7])
assert (count,best) == (497,61)
print(16,count,best,59)
